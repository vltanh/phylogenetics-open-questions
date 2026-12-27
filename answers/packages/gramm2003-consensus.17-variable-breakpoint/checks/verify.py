"""Verify exact signed breakpoint median decisions on finite synthetic profiles."""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, permutations, product
import json
from pathlib import Path

START = (0, 0, 0)
END = (0, 0, 1)


def edge(a, b):
    return tuple(sorted((a, b)))


def adjacency(word):
    path = [START]
    for family, copy, forward in word:
        path.extend(((family, copy, int(not forward)), (family, copy, int(forward))))
    path.append(END)
    return frozenset(edge(a, b) for a, b in zip(path[::2], path[1::2]))


def labels(word, maxima):
    """All injective labels in each family's shared universe."""
    positions = {
        family: [i for i, signed in enumerate(word) if abs(signed) == family]
        for family in sorted(set(map(abs, word)))
    }
    choices = [permutations(range(1, maxima[g] + 1), len(pos)) for g, pos in positions.items()]
    for selected in product(*choices):
        copies = dict((i, c) for pos, items in zip(positions.values(), selected)
                      for i, c in zip(pos, items))
        yield tuple((abs(signed), copies[i], signed > 0) for i, signed in enumerate(word))


def copy_vertices(inventory):
    return tuple((family, copy) for family, count in sorted(inventory.items())
                 for copy in range(1, count + 1))


def unanimous_blocks(vertices, unanimous):
    """Paths through the selected gene edges and all unanimous adjacencies."""
    neighbors = defaultdict(list)
    connections = list(unanimous)
    for g, c in vertices:
        connections.append(((g, c, 0), (g, c, 1)))
    for a, b in connections:
        neighbors[a].append(b)
        neighbors[b].append(a)

    nodes = {START, END} | {(g, c, sign) for g, c in vertices for sign in (0, 1)}
    visited = set()
    blocks = []
    for endpoint in sorted(nodes):
        if endpoint in visited or len(neighbors[endpoint]) == 2:
            continue
        path, current = [], endpoint
        while current is not None:
            assert current not in visited
            visited.add(current)
            path.append(current)
            unvisited = [other for other in neighbors[current] if other not in visited]
            assert len(unvisited) <= 1
            current = unvisited[0] if unvisited else None
        blocks.append(tuple(path))
    assert visited == nodes
    return blocks


def best_join(blocks, votes):
    """Held–Karp transition over all oriented nonterminal blocks."""
    first = next(path for path in blocks if START in path)
    if first[-1] == START:
        first = first[::-1]
    if END in first:
        assert len(blocks) == 1 and first[-1] == END
        return 0, first
    last = next(path for path in blocks if END in path)
    if last[0] == END:
        last = last[::-1]
    middle = [path for path in blocks if START not in path and END not in path]

    @cache
    def dp(mask, tail):
        if not mask:
            return votes[edge(tail, last[0])], last
        best = None
        for j, block in enumerate(middle):
            if not mask & (1 << j):
                continue
            for path in (block, block[::-1]):
                suffix_weight, remainder = dp(mask ^ (1 << j), path[-1])
                candidate = (votes[edge(tail, path[0])] + suffix_weight, path + remainder)
                if best is None or candidate[0] > best[0]:
                    best = candidate
        return best

    score, remainder = dp((1 << len(middle)) - 1, first[-1])
    return score, first + remainder


def labelled_decision(inputs, inventory, budget):
    vertices = copy_vertices(inventory)
    available = {START, END} | {(g, c, end) for g, c in vertices for end in (0, 1)}
    votes = Counter(e for edges in inputs for e in edges if set(e) <= available)
    assert available <= {START, END} | {v for edges in inputs for e in edges for v in e}
    unanimous = {e for e, count in votes.items() if count == len(inputs)}
    joins = len(vertices) + 1 - len(unanimous)
    if joins > budget:
        return None
    blocks = unanimous_blocks(vertices, unanimous)
    score, path = best_join(blocks, votes)
    weight = len(inputs) * len(unanimous) + score
    cost = sum(map(len, inputs)) + len(inputs) * (len(vertices) + 1) - 2 * weight
    if cost > budget:
        return None
    word = tuple(g if b[2] else -g for (g, _, _), b in zip(path[1::2], path[2::2]))
    return cost, word


def solve(profile, budget, prescribed=None):
    counts = [Counter(map(abs, word)) for word in profile]
    families = sorted(set().union(*(c.keys() for c in counts)))
    minima = {g: min(c[g] for c in counts) for g in families}
    maxima = {g: max(c[g] for c in counts) for g in families}
    if sum(maxima[g] - minima[g] for g in families) > budget:
        return None
    if prescribed is None:
        vectors = (dict(zip(families, vector)) for vector in product(
            *(range(minima[g], maxima[g] + 1) for g in families)
        ))
    else:
        assert all(minima[g] <= prescribed.get(g, 0) <= maxima[g] for g in families)
        assert set(prescribed) <= set(families)
        vectors = (prescribed,)
    leaf_choices = [tuple(map(adjacency, labels(word, maxima))) for word in profile]
    best = None
    for inventory in vectors:
        for inputs in product(*leaf_choices):
            candidate = labelled_decision(inputs, inventory, budget)
            if candidate is not None and (best is None or candidate[0] < best[0]):
                best = candidate
    return best


def signed_words(unsigned):
    for order in set(permutations(unsigned)):
        for signs in product((-1, 1), repeat=len(order)):
            yield tuple(s * g for s, g in zip(signs, order))


@cache
def direct_pair_cost(left, right):
    """Brute-force occurrence matchings, without shared copy labels."""
    a = adjacency(tuple((abs(g), i + 1, g > 0) for i, g in enumerate(left)))
    left_pos = range(len(left))

    def candidates(i, used):
        if i == len(right):
            yield ()
            return
        signed = right[i]
        eligible = [j for j in left_pos if abs(left[j]) == abs(signed) and j not in used]
        for j in eligible + [len(left) + i]:
            for suffix in candidates(i + 1, used | {j}):
                yield ((abs(signed), j + 1, signed > 0),) + suffix

    return min(len(a ^ adjacency(word)) for word in candidates(0, set()))


def independently_best(profile):
    counts = [Counter(map(abs, word)) for word in profile]
    alphabet = sorted(set().union(*(c.keys() for c in counts)))
    inventories = product(*(range(min(c[g] for c in counts),
                                  max(c[g] for c in counts) + 1) for g in alphabet))
    return min(sum(direct_pair_cost(median, word) for word in profile)
               for copy_counts in inventories
               for median in signed_words(tuple(g for g, m in zip(alphabet, copy_counts)
                                               for _ in range(m))))


def check_profile(profile):
    optimum = independently_best(profile)
    result = solve(profile, optimum)
    assert result is not None and result[0] == optimum, (profile, optimum, result)
    assert sum(direct_pair_cost(result[1], word) for word in profile) == optimum
    if optimum:
        assert solve(profile, optimum - 1) is None, profile
    return optimum


def verify():
    words = tuple(sorted({word for unsigned in ((), (1,), (2,), (1, 1), (1, 2),
                                               (2, 2), (1, 1, 2), (1, 2, 2))
                          for word in signed_words(unsigned)}))
    pairs = tuple(combinations_with_replacement(words, 2))
    triples = tuple(combinations_with_replacement([w for w in words if len(w) <= 2], 3))
    maximum_optimum = max(map(check_profile, pairs + triples))

    # The unanimously supported terminal path occupies the whole median.
    assert solve(((1, 2), (1, 2)), 0) == (0, (1, 2))
    assert check_profile(((), ())) == 0
    # A missing unanimous edge can close a cycle or complete s–t too soon
    # within the supported forest of a valid median candidate.
    fixtures = (
        (((-4, -3, -1, -2), (-3, 4, -1, -2), (-4, 2, 1, 3)),
         (1, -4, 2, -3), "cycle"),
        (((-3, 1, -2, 4), (-3, 2, -1, 4), (3, -1, -2, 4)),
         (3, -1, 4, -2), "terminal"),
    )
    for inputs, candidate, obstruction in fixtures:
        maxima = dict.fromkeys(range(1, 5), 1)
        reference = [adjacency(next(labels(w, maxima))) for w in inputs]
        supported = frozenset.union(*reference)
        common = frozenset.intersection(*reference)
        used = adjacency(next(labels(candidate, maxima)))
        a, b = next(iter(common - used))
        blocks = unanimous_blocks(copy_vertices(maxima), used & supported)
        left = next(path for path in blocks if a in path)
        right = next(path for path in blocks if b in path)
        if obstruction == "cycle":
            assert left == right
        else:
            assert left != right
            assert {START, END} <= set(left + right)
            assert len(left) + len(right) < 2 * len(maxima) + 2
        assert check_profile(inputs) == 10
    # Both gap provenance and the repeated occurrences affect the score.
    assert direct_pair_cost((1, 3, 2), (1, 2)) == 3
    repeated_pair = ((-2, -1, -1), (-2, 1, 1))
    maxima = {1: 2, 2: 1}
    first_labelled = [adjacency(next(labels(w, maxima))) for w in repeated_pair]
    assert len(first_labelled[0] ^ first_labelled[1]) == 6
    assert direct_pair_cost(*repeated_pair) == 4
    # New joins may have zero votes. Mixed copy counts and fixed inventories
    # still return a valid labelled-prefix optimum.
    mixed = ((1, -1, 2), (1, 2), (-2, 1, -2))
    counts = (2, 2)
    expected = min(sum(direct_pair_cost(m, w) for w in mixed)
                   for m in signed_words(tuple(g for g, c in enumerate(counts, 1) for _ in range(c))))
    assert solve(mixed, expected, dict(enumerate(counts, 1)))[0] == expected
    return {
        "two_input_profiles": len(pairs),
        "three_input_profiles": len(triples),
        "maximum_optimum_on_exhaustive_profiles": maximum_optimum,
        "obstructed_four_gene_profiles_checked": len(fixtures),
        "fixed_inventory_repeated_profile_optimum": expected,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    result = json.dumps(verify(), indent=2) + "\n"
    target = Path(__file__).with_name("results.json")
    if options.write:
        target.write_text(result)
    else:
        assert result == target.read_text(), "Verification output disagrees with results.json"
    print(result, end="")
