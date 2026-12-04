"""Exact finite checks for the anchor-ladder binary completion."""

from collections import Counter
from functools import cache
from itertools import combinations, product


def compatible(a, b):
    common = a & b
    return common == 0 or common == a or common == b


def join_blocks(blocks, clades):
    result = 0
    for b in blocks:
        assert b and not result & b
        result |= b
        if result.bit_count() >= 2:
            clades.add(result)
    return result


def profile(n, edges, colors, k):
    """Build literal binary input clades, oriented away from a common outgroup."""
    assert k >= 3 and all(colors[u] != colors[v] for u, v in edges)
    base = [1 << v for v in range(n)]
    for i, (u, v) in enumerate(edges, n):
        base[u] |= 1 << i
        base[v] |= 1 << i
    lengths = [b.bit_count() for b in base] + [2 * n + len(edges) + k] * k
    count = n + len(edges)
    marks = []
    for length in lengths:
        marks.append(tuple(1 << j for j in range(count, count + 2 + length)))
        count += 2 + length
    anchors, tails = [], []
    for p, q, *block in marks:
        h, f = set(), set()
        join_blocks((p, q, *block), h)
        join_blocks((q, *block), f)
        anchors.append(h)
        tails.append(f)
    cores = [orig | sum(marks[v]) for v, orig in enumerate(base)]
    poison = [set() for _ in marks]
    trees = []
    for i in range(k):
        clades = set()
        items = []
        for v, orig in enumerate(base):
            if i == colors[v]:
                p, q, *block = marks[v]
                others = [1 << j for j in range(n + len(edges)) if orig >> j & 1]
                left = join_blocks((p, *others), poison[v])
                right = q | sum(block)
                clades.update(poison[v] | tails[v])
                assert left | right == cores[v]
                clades.add(cores[v])
                items.append(cores[v])
            else:
                items.append(sum(marks[v]))
                clades.update(anchors[v])
        for j in range(k):
            if j != i:
                clades.update(anchors[n+j])
                items.append(sum(marks[n+j]))
        allocated = sum(items)
        other = [1 << j for j in range(n + len(edges)) if not (allocated >> j & 1)]
        p, q, *block = marks[n+i]
        left = join_blocks((p, *items, *other), poison[n+i])
        right = q | sum(block)
        assert left | right == (1 << count) - 1 and not left & right
        clades.update(poison[n+i] | tails[n+i])
        # Root clade is excluded. Adding the outgroup gives a binary unrooted tree.
        assert len(clades) == count - 2
        assert all(compatible(a, b) for a, b in combinations(clades, 2))
        trees.append(clades)
    return trees, cores, anchors, poison, tails, lengths


def max_weight(weights, edges):
    """Independent-set score via exact deletion recursion and component splitting."""
    adjacency = [0] * len(weights)
    for a, b in edges:
        adjacency[a] |= 1 << b
        adjacency[b] |= 1 << a

    @cache
    def solve(mask):
        if not mask:
            return 0
        component = mask & -mask
        pending = component
        while pending:
            bit = pending & -pending
            pending ^= bit
            new = adjacency[bit.bit_length() - 1] & mask & ~component
            component |= new
            pending |= new
        if component != mask:
            return solve(component) + solve(mask ^ component)
        v = max((i for i in range(len(weights)) if mask >> i & 1),
                key=lambda i: (adjacency[i] & mask).bit_count())
        remain = mask ^ (1 << v)
        return max(solve(remain), weights[v] + solve(remain & ~adjacency[v]))

    return solve((1 << len(weights)) - 1)


def max_tree_value(weights):
    clades = list(weights)
    return max_weight(
        [weights[c] for c in clades],
        ((a, b) for a, b in combinations(range(len(clades)), 2) if not compatible(clades[a], clades[b]))
    )


def check_profile(n, edges, colors, k, exhaustive=True):
    trees, cores, anchors, poison, tails, lengths = profile(n, edges, colors, k)
    assert len({frozenset(t) for t in trees}) == k
    weights = Counter(c for t in trees for c in t)
    partition = [set(cores), *anchors, *poison, *tails]
    assert set(weights) == set().union(*partition)
    assert len(weights) == sum(map(len, partition))
    assert all(weights[c] == 1 for c in cores)
    assert all(not compatible(cores[a], cores[b]) == ((a, b) in edges)
               for a, b in combinations(range(n), 2))
    for i, (a_bank, p_bank, t_bank, width) in enumerate(zip(anchors, poison, tails, lengths)):
        assert len(a_bank) == width + 1 and len(t_bank) == width and len(p_bank) <= width
        assert all(weights[c] == k - 1 for c in a_bank)
        assert all(weights[c] == 1 for c in p_bank | t_bank)
        assert all(not compatible(h, c) for h in a_bank for c in p_bank)
        assert all(compatible(h, c) for h in a_bank for c in cores)
        for j in range(len(anchors)):
            if j != i:
                assert all(compatible(h, c) for h in a_bank for c in anchors[j] | poison[j] | tails[j])
        for tail in t_bank:
            assert sum(not compatible(h, tail) for h in a_bank) == tail.bit_count() - 1

    baseline = sum((k - 1) * len(row) for row in anchors)
    keep_anchors = set().union(*anchors)
    def score(c):
        return sum(weights[x] for x in c)
    for tree in trees:
        normalized = (tree & set(cores)) | keep_anchors
        assert all(compatible(a, b) for a, b in combinations(normalized, 2))
        assert score(normalized) >= score(tree)
    if exhaustive:
        assert max_tree_value(weights) == baseline + max_weight([1] * n, edges)
    return len(weights)


def subdivide(n, edges):
    colors = [0] * n
    replaced = []
    for u, v in edges:
        a = len(colors)
        colors.extend((1, 2))
        replaced.extend((tuple(sorted((u, a))), (a, a+1), tuple(sorted((a+1, v)))))
    return len(colors), tuple(replaced), tuple(colors)


def graph_checks():
    count = 0
    for n in range(1, 5):
        choices = tuple(combinations(range(n), 2))
        for flags in product((False, True), repeat=len(choices)):
            edges = tuple(e for e, flag in zip(choices, flags) if flag)
            N, substituted, colors = subdivide(n, edges)
            assert all(colors[u] != colors[v] for u, v in substituted)
            assert max_weight([1] * N, substituted) == max_weight([1] * n, edges) + len(edges)
            count += 1
    return count


if __name__ == "__main__":
    subdivisions = graph_checks()
    samples = [
        (1, (), (0,), 3),
        (2, ((0, 1),), (0, 1), 4),
        (3, ((0, 1), (1, 2)), (0, 1, 2), 3),
        (3, ((0, 1), (0, 2), (1, 2)), (0, 1, 2), 3),
        (3, ((0, 1), (0, 2), (1, 2)), (0, 1, 2), 4),
        (4, ((0, 1), (0, 2), (1, 2), (2, 3)), (0, 1, 2, 0), 3),
        (4, ((0, 1), (0, 2), (1, 2), (2, 3)), (0, 1, 2, 0), 4),
    ]
    for example in samples:
        check_profile(*example)
    N, edges, colors = subdivide(4, tuple(combinations(range(4), 2)))
    check_profile(N, edges, colors, 3, exhaustive=False)
    print(f"Verified {subdivisions} odd subdivisions, {len(samples)} exact binary profile optima,")
    print("and the full split and weight partition on a subdivided cubic instance.")
