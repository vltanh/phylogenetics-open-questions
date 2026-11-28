"""Exact certificates for rooted, unranked wicked forests on six and seven taxa.

Run with Python 3.10+; only the standard library is used. A lineage is its
leaf bitmask. Bit s in a topology records an internal clade with leaf mask s.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import comb, prod


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


@cache
def topologies(leaves):
    if leaves.bit_count() == 1:
        return (0,)
    result = []
    left = (leaves - 1) & leaves
    while left:
        right = leaves ^ left
        if left < right:
            result.extend(a | b | (1 << leaves)
                          for a in topologies(left) for b in topologies(right))
        left = (left - 1) & leaves
    return tuple(result)


def children(tree, node):
    internal = (m for m in bits(tree) if m != node and m & node == m)
    left = max(internal, key=int.bit_count, default=node & -node)
    return left, left ^ node


def postorder(tree, node):
    if node.bit_count() == 1:
        return []
    left, right = children(tree, node)
    return postorder(tree, left) + postorder(tree, right) + [node]


def history_counts(tree, full):
    """Count ordered within-population pair choices by event counts and topology."""
    def visit(node):
        if node.bit_count() == 1:
            return [((), (node,), 0, 1)]
        left, right = children(tree, node)
        output = Counter()
        left_states, right_states = visit(left), visit(right)
        for ya, la, ta, ca in left_states:
            for yb, lb, tb, cb in right_states:
                start = tuple(sorted(la + lb))
                level = Counter({(start, ta | tb): ca * cb})
                for count in range(len(start)):
                    following = Counter()
                    for (lines, gene), multiplicity in level.items():
                        if node != full or len(lines) == 1:
                            output[ya + yb + (count,), lines, gene] += multiplicity
                        for a, b in combinations(lines, 2):
                            merged = a | b
                            after = tuple(sorted((set(lines) - {a, b}) | {merged}))
                            following[after, gene | (1 << merged)] += multiplicity
                    level = following
        return [(y, lines, gene, count)
                for (y, lines, gene), count in output.items()]

    rows = defaultdict(Counter)
    for y, _, gene, count in visit(full):
        rows[y][gene] += count
    return rows


def rename(clades, table):
    return sum(1 << table[m] for m in clades)


def fixed_size_cliques(chosen, candidates, graph, size):
    """Greedy independent colour classes bound the size of a clique in a prefix."""
    if len(chosen) == size:
        yield chosen
        return
    remaining, color, order = candidates, 0, []
    while remaining:
        color += 1
        independent = remaining
        while independent:
            bit = independent & -independent
            i = bit.bit_length() - 1
            order.append((i, color))
            remaining ^= bit
            independent = (independent ^ bit) & ~graph[i]
    for i, color in reversed(order):
        if len(chosen) + color < size:
            return
        yield from fixed_size_cliques(chosen + [i], candidates & graph[i], graph, size)
        candidates ^= 1 << i


def upper(n, forbidden_size):
    full = (1 << n) - 1
    trees = topologies(full)
    indices = {t: i for i, t in enumerate(trees)}
    assert len(indices) == len(trees) == prod(range(1, 2*n-2, 2))
    clades = [tuple(bits(t)) for t in trees]
    perms = list(permutations(range(n)))
    pindex = {p: i for i, p in enumerate(perms)}
    inverses = [pindex[tuple(p.index(j) for j in range(n))] for p in perms]
    maps = [[sum(1 << p[j] for j in bits(m)) for m in range(full+1)] for p in perms]

    reps, orbits, orientations, rows, possible = [], [], {}, [], []
    for i, tree in enumerate(trees):
        if i in orientations:
            continue
        shape = len(reps)
        orbit = {indices[rename(clades[i], tab)]: pi for pi, tab in enumerate(maps)}
        reps.append(i)
        orbits.append(orbit)
        orientations.update({j: (shape, pi) for j, pi in orbit.items()})
        counts = list(history_counts(tree, full).values())
        rows.append(counts)
        possible.append({indices[g] for row in counts for g, value in row.items()
                         if value > row[tree]})

    def orient(i, j):
        shape, pi = orientations[i]
        return shape, indices[rename(clades[j], maps[inverses[pi]])]

    graph = [0] * len(trees)
    for shape, i in enumerate(reps):
        neighbors = []
        for j in possible[shape]:
            other, relabeled_i = orient(j, i)
            if relabeled_i in possible[other]:
                neighbors.append(j)
        for vertex, pi in orbits[shape].items():
            graph[vertex] = sum(1 << indices[rename(clades[j], maps[pi])]
                                for j in neighbors)

    @cache
    def difference(shape, gene_index):
        own, gene = trees[reps[shape]], trees[gene_index]
        return tuple(row[gene] - row[own] for row in rows[shape])

    @cache
    def blocked_at(shape, j, k):
        d1, d2 = difference(shape, j), difference(shape, k)
        return all(a + b <= 0 for a, b in zip(d1, d2))

    def blocked(family):
        for i in family:
            shape = orientations[i][0]
            others = sorted(orient(i, j)[1] for j in family if i != j)
            if any(blocked_at(shape, j, k) for j, k in combinations(others, 2)):
                return True
        return False

    if n == 7:
        # All nine pass the two directed single-rival tests for every pair.
        proper_clades = ((12,28,34,62,65), (12,34,65,81,115), (12,34,50,65,115),
                         (12,28,34,98,99), (12,34,65,81,93), (12,28,34,65,93),
                         (12,44,46,65,81), (12,34,50,76,77), (12,34,50,62,65))
        nine = [indices[(1 << full) + sum(1 << s for s in entry)]
                for entry in proper_clades]
        assert all(graph[i] >> j & 1 for i, j in combinations(nine, 2))
        assert all(not any(fixed_size_cliques([i], graph[i], graph, 10)) for i in reps)

    counts = []
    for i in reps:
        count = 0
        for family in fixed_size_cliques([i], graph[i], graph, forbidden_size):
            assert blocked(family), ("unexcluded family", n, family)
            count += 1
        counts.append(count)
    edges = sum(neighbors.bit_count() for neighbors in graph) // 2
    print(f"n={n}: {len(trees)} trees, {len(reps)} shapes, {edges} edges, "
          f"rooted clique checks by representative {counts}")
    return edges, sum(counts)


def per_sequence(a, b, survival):
    """Probability of a specified ordered merge sequence ending with b lineages."""
    rates = [comb(k, 2) for k in range(b, a+1)]
    return sum(survival**rate / prod(other-rate for other in rates if other != rate)
               for rate in rates)


# Postorder (proper clade mask, 1000 * (1 - exp(-length))).
WITNESS = (
    ((12,50),(18,50),(30,1),(62,1),(65,1)),
    ((12,1),(13,1),(77,55),(18,270),(50,1)),
    ((18,1),(19,1),(83,55),(12,270),(44,1)),
    ((12,1),(44,1),(65,32),(109,1),(18,990)),
    ((65,76),(97,6),(12,248),(109,20),(18,990)),
    ((18,1),(50,1),(65,32),(115,1),(12,990)),
    ((65,76),(97,6),(18,248),(115,20),(12,990)),
)


def lower_seven():
    full = 127
    trees = [(1 << full) + sum(1 << s for s, _ in row) for row in WITNESS]
    assert len(set(trees)) == 7 and set(trees) <= set(topologies(full))
    for own, row in zip(trees, WITNESS):
        survival = {s: Fraction(1000-h, 1000) for s, h in row}
        order = postorder(own, full)
        values = [Fraction(0) for _ in trees]
        mass = Fraction(0)
        for y, counts in history_counts(own, full).items():
            w = Fraction(1)
            for s, k in zip(order, y):
                a = s.bit_count() - sum(v for t, v in zip(order, y) if t != s and t&s == t)
                if s == full:
                    assert a-k == 1
                    w /= prod(comb(h, 2) for h in range(2, a+1))
                else:
                    w *= per_sequence(a, a-k, survival[s])
            assert w > 0
            mass += w * sum(counts.values())
            for j, t in enumerate(trees):
                values[j] += w * counts[t]
        assert mass == 1
        matching = values[trees.index(own)]
        gap = min(value-matching for t, value in zip(trees, values) if t != own)
        assert gap > Fraction(3, 100000)
        print(f"seven-taxon row {trees.index(own)+1}: exact minimum gap {gap}")


if __name__ == "__main__":
    lower_seven()
    six_edges, six_candidates = upper(6, 4)
    seven_edges, seven_candidates = upper(7, 8)
    assert (six_edges, six_candidates) == (6885, 0)
    assert (seven_edges, seven_candidates) == (1467585, 1072)
