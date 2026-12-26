"""Finite checks of circular genome objectives and the binary block formula."""

from collections import deque
from itertools import combinations, permutations, product
from math import gcd
from random import Random


def trees(leaves):
    """Use negative internal labels. Insert a new leaf on every possible edge."""
    if len(leaves) == 3:
        yield [(-1, leaf) for leaf in leaves]
        return
    for edges in trees(leaves[:-1]):
        u = 2 - len(leaves)
        for i, (a, b) in enumerate(edges):
            yield edges[:i] + edges[i + 1:] + [(a, u), (b, u), (u, leaves[-1])]


def vertices(edges):
    return sorted({vertex for edge in edges for vertex in edge})


def change_count(edges, values):
    return sum(values[a] != values[b] for a, b in edges)


def binary_optimum(edges, leaves, column):
    inner = [u for u in vertices(edges) if u < 0]
    return min(
        change_count(edges, dict(zip(leaves + inner, column + states)))
        for states in product((False, True), repeat=len(inner))
    )


def binary_extension(edges, leaves, column):
    inner = [u for u in vertices(edges) if u < 0]
    labelings = (
        dict(zip(leaves + inner, column + states))
        for states in product((False, True), repeat=len(inner))
    )
    return min(labelings, key=lambda values: change_count(edges, values))


def guarded(bits):
    return (1,) + tuple(value for i, bit in enumerate(bits)
                        for value in ((1 if bit else -1) * (2 * i + 2), 2 * i + 3))


def adjacencies(genome):
    return {
        frozenset(((abs(a), a < 0), (abs(b), b > 0)))
        for a, b in zip(genome, genome[1:] + genome[:1])
    }


def canonical(genome):
    if -1 in genome:
        genome = tuple(-x for x in reversed(genome))
    i = genome.index(1)
    return genome[i:] + genome[:i]


def reversal_distances(start):
    seen = {start: 0}
    queue = deque([start])
    while queue:
        word = queue.popleft()
        for i in range(len(word)):
            shifted = word[i:] + word[:i]
            for k in range(1, len(word)):
                candidate = canonical(tuple(-x for x in reversed(shifted[:k])) + shifted[k:])
                if candidate not in seen:
                    seen[candidate] = seen[word] + 1
                    queue.append(candidate)
    return seen


def test_unrestricted_small():
    all_words = [
        (1,) + tuple(sign * marker for sign, marker in zip(signs, perm))
        for perm in permutations([2, 3]) for signs in product((-1, 1), repeat=2)
    ]
    distances = {word: reversal_distances(word) for word in all_words}
    assert all(set(row) == set(all_words) for row in distances.values())
    cases = 0
    for n in (3, 4):
        leaves = list(range(n))
        for edges in trees(leaves):
            inner = [u for u in vertices(edges) if u < 0]
            for bits in product((False, True), repeat=n):
                min_bp, min_inv = float("inf"), float("inf")
                terminal = [guarded((bit,)) for bit in bits]
                for states in product(all_words, repeat=len(inner)):
                    pos = dict(zip(leaves + inner, terminal + list(states)))
                    bp = sum(len(adjacencies(pos[a]) - adjacencies(pos[b])) for a, b in edges)
                    inv = sum(distances[pos[a]][pos[b]] for a, b in edges)
                    min_bp, min_inv = min(min_bp, bp), min(min_inv, inv)
                p = binary_optimum(edges, leaves, bits)
                assert (min_bp, min_inv) == (2 * p, p)
                cases += 1
    return cases


def test_cut_counts():
    cases = 0
    for n in range(3, 7):
        leaves = set(range(n))
        for edges in trees(sorted(leaves)):
            for inside in product((False, True), repeat=2 * n - 2):
                U = {u for u, selected in zip(vertices(edges), inside) if selected}
                if len(U & leaves) <= 1:
                    assert sum((a in U) != (b in U) for a, b in edges) >= len(U)
                    cases += 1
    return cases


def pad(step, q, core_size):
    return ((core_size + 1,) +
            tuple(core_size + 2 + i * step % q for i in range(2, q + 2)) +
            (core_size + q + 2,))


def test_padding():
    rng = Random(608)
    cases = 0
    for n, q in ((3, 5), (4, 7), (5, 7), (6, 9), (6, 11), (5, 15)):
        leaves = list(range(n))
        for edges in trees(leaves):
            steps = [d for d in range(1, q) if gcd(d, q) == 1]
            assert len(steps) >= n
            core = 5
            columns = [tuple(rng.choice((False, True)) for _ in leaves) for _ in range(2)]
            extensions = [binary_extension(edges, leaves, c) for c in columns]
            terminals = {
                v: guarded(tuple(A[v] for A in extensions)) + pad(steps[v], q, core)
                for v in leaves
            }
            parts = {
                v: guarded(tuple(A[v] for A in extensions)) + pad(1, q, core)
                for v in vertices(edges) if v < 0
            }
            end_set = {(x, a) for x in range(core + 2, core + q + 2)
                       for a in (False, True)} | {(core + 1, False), (core + q + 2, True)}
            for v, u in combinations(leaves, 2):
                hamming = sum(col[u] != col[v] for col in columns)
                assert len(adjacencies(terminals[u]) - adjacencies(terminals[v])) == (
                    q + 1 + 2 * hamming)
            optimum = 2 * sum(binary_optimum(edges, leaves, c) for c in columns)
            optimum += (n - 1) * (q + 1)
            full = terminals | parts
            assert sum(len(adjacencies(full[u]) - adjacencies(full[v]))
                       for u, v in edges) == optimum
            for v in parts:
                markers = rng.sample(range(1, len(parts[v]) + 1), len(parts[v]))
                parts[v] = tuple(x * rng.choice((-1, 1)) for x in markers)
            full = {v: adjacencies(word) for v, word in (terminals | parts).items()}
            possible = set.union(*full.values())
            private = {f for f in possible if f & end_set}
            assert all(sum(f in full[v] for v in leaves) <= 1 for f in private)
            assert sum(len((full[u] ^ full[v]) & private)
                       for u, v in edges) >= (2 * n - 2) * (q + 1)
            assert sum(len(full[u] - full[v]) for u, v in edges) >= optimum
            cases += 1
    return cases


def test_graft():
    # Copies of leaf 0 carry the clades {4,5} and {4,5,6}.
    old = [(False, False, True, True), (False, True, False, True)] * 2
    leaves = list(range(7))
    duplicate = [col + (col[0],) * 3 for col in old]
    forced = [tuple(v == u for v in leaves) for u in leaves]
    forced += [tuple(v in clade for v in leaves) for clade in ((4, 5), (4, 5, 6))]
    ref = min(sum(binary_optimum(e, leaves[:4], c) for c in old)
              for e in trees(leaves[:4]))
    all_scores = [(sum(binary_optimum(e, leaves, c) for c in duplicate + forced * 2), e)
                  for e in trees(leaves)]
    optimum = min(score for score, _ in all_scores)
    assert optimum == ref + 2 * len(forced)
    winners = [edges for score, edges in all_scores if score == optimum]
    for edges in winners:
        cuts = []
        for split in forced:
            values = binary_extension(edges, leaves, split)
            edge, = [(a, b) for a, b in edges if values[a] != values[b]]
            cuts.append(edge)
        assert len(set(cuts)) == len(forced)
        assert all(a < 0 and b < 0 for a, b in cuts[-2:])
    return len(winners)


def incompatible(col, other):
    return len(set(zip(col, other))) == 4


def components(columns):
    unused = set(range(len(columns)))
    while unused:
        part = {unused.pop()}
        while added := {j for j in unused if any(
                incompatible(columns[i], columns[j]) for i in part)}:
            part |= added
            unused -= added
        yield sorted(part)


def block_steiner(columns, weights):
    terminals = set(zip(*columns))
    eligible = [
        row for row in product((False, True), repeat=len(columns))
        if all(any(t[i] == row[i] and t[j] == row[j] for t in terminals)
               for i, j in product(range(len(columns)), repeat=2))
    ]
    graph = []
    for a, b in combinations(eligible, 2):
        changes = [i for i in range(len(columns)) if a[i] != b[i]]
        if len(changes) == 1:
            graph.append((weights[changes[0]], a, b))
    graph.sort()
    optional = sorted(set(eligible) - terminals)
    best = float("inf")
    for chosen in product((False, True), repeat=len(optional)):
        candidates = terminals | {x for x, include in zip(optional, chosen) if include}
        groups = {x: {x} for x in candidates}
        total, joins = 0, 0
        for weight, a, b in graph:
            if a in groups and b in groups and groups[a] != groups[b]:
                merged = groups[a] | groups[b]
                for x in merged:
                    groups[x] = merged
                total += weight
                joins += 1
        if joins + 1 == len(candidates):
            best = min(best, total)
    return best


def test_block_formula():
    columns = [tuple(i in group for i in range(6))
               for group in ({1, 2}, {1, 3}, {0, 4}, {4, 5}, {0})]
    expected = [[0, 1], [2, 3], [4]]
    assert list(components(columns)) == expected
    for weights in ((1, 1, 1, 1, 1), (8, 8, 3, 9, 53), (3, 4, 1, 3, 9)):
        projected = sum(block_steiner([columns[i] for i in C], [weights[i] for i in C])
                        for C in expected)
        direct = min(sum(weight * binary_optimum(e, list(range(6)), c)
                         for weight, c in zip(weights, columns))
                     for e in trees(list(range(6))))
        assert projected == direct


def test_cube_metric():
    words = {bits: guarded(bits) + (-6,) for bits in product((False, True), repeat=2)}
    for x, start in words.items():
        dist = reversal_distances(start)
        for y, end in words.items():
            hamming = sum(a != b for a, b in zip(x, y))
            assert dist[end] == hamming
            assert len(adjacencies(start) - adjacencies(end)) == 2 * hamming
    # Nonunit steps can repeat a marker. An even modulus can repeat the first joint.
    assert len(set(pad(3, 9, 5))) < 11
    assert pad(1, 8, 5)[:2] == pad(5, 8, 5)[:2]


def test_eligible_minima():
    for n in range(3, 6):
        leaves = list(range(n))
        columns = list(product((False, True), repeat=n))
        for edges in trees(leaves):
            inner = [u for u in vertices(edges) if u < 0]
            assignments = []
            for column in columns:
                optimum = binary_optimum(edges, leaves, column)
                candidates = [dict(zip(leaves + inner, column + labels))
                              for labels in product((False, True), repeat=len(inner))]
                minimizers = [a for a in candidates if change_count(edges, a) == optimum]
                if optimum <= 1:
                    assert len(minimizers) == 1
                chosen = min(minimizers, key=lambda a: sum(x != column[0] for x in a.values()))
                assignments.append(chosen)
            for a, b in product(assignments, repeat=2):
                allowed = {(a[i], b[i]) for i in leaves}
                assert all((a[v], b[v]) in allowed for v in inner)


def test_component_family():
    # A strict subset of the true component would count the first split twice.
    full_square = [(0, 0, 1, 1), (0, 1, 0, 1)]
    assert list(components(full_square)) == [[0, 1]]
    assert block_steiner(full_square, [1, 1]) == 3
    assert block_steiner(full_square[:1], [1]) == 1
    leaves = list(range(5))
    splits = [(False,) + suffix for suffix in product((False, True), repeat=4)
              if any(suffix)]
    scores = [{c: binary_optimum(edges, leaves, c) for c in splits}
              for edges in trees(leaves)]
    for columns in combinations(splits, 3):
        for weights in ((1, 3, 7), (0, 1, 4)):
            direct = min(sum(w * s[c] for c, w in zip(columns, weights)) for s in scores)
            projected = sum(block_steiner([columns[i] for i in C], [weights[i] for i in C])
                            for C in components(columns))
            assert direct == projected == block_steiner(columns, weights)


if __name__ == "__main__":
    test_cube_metric()
    test_eligible_minima()
    test_component_family()
    print("Fixed suffixes, eligibility, split uniqueness and component families verified")
    print(f"{test_unrestricted_small()} exhaustive unrestricted ancestral cases")
    print(f"{test_cut_counts()} exhaustive vertex-cut cases")
    print(f"{test_padding()} realized pads and unrestricted mixed-label checks")
    print(f"{test_graft()} optimal topologies with both forced graft splits")
    test_block_formula()
    print("Weighted block score agrees with all-topology optimization")
