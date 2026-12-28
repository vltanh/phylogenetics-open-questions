"""Check the rational inequalities and small TBR moves by exact enumeration."""

from fractions import Fraction as Q


def check_constants():
    p = Q(1, 100)
    child_error = 1 + 8 * p
    assert 9 * p + 2 * child_error <= 3
    assert child_error**2 + 6 * child_error <= 8
    assert 3 + 8 * p <= 4
    assert 1 + 16 * p == Q(29, 25)
    assert 2 * (1 - p)**5 * (1 - 4*p)**4 >= Q(8, 5)
    assert Q(8, 5) - Q(29, 25) >= Q(2, 5)
    log_lower = Q(1, 6) - Q(1, 72)
    log_upper = log_lower + Q(1, 648)
    assert Q(29, 150) - Q(27, 20) * log_lower <= -Q(1, 100)
    assert Q(27, 20) * log_upper - Q(8, 35) <= -Q(1, 100)


def fitch(tree, bits):
    if isinstance(tree, int):
        return 0, 1 << ((bits >> tree) & 1)
    left_cost, left_set = fitch(tree[0], bits)
    right_cost, right_set = fitch(tree[1], bits)
    both = left_set & right_set
    return left_cost + right_cost + (not both), both or left_set | right_set


def fringe_fold(fringe, tail):
    for branch in reversed(fringe):
        tail = branch, tail
    return tail


def moved(outer, fringe, off, far):
    return (outer, fringe_fold(fringe, (off, far))), (far, (off, fringe_fold(fringe[::-1], outer)))


def unrooted(display, n):
    edges = []
    next_internal = n

    def add(tree):
        nonlocal next_internal
        if isinstance(tree, int):
            return tree
        node = next_internal
        next_internal += 1
        for child in tree:
            edges.append((node, add(child)))
        return node

    root = add(display[0])
    edges.append((root, add(display[1])))
    assert next_internal == 2 * n - 2
    return edges, root


def graph_scores(edges, n):
    """Minimize over all internal states, independently of the Fitch recursion."""
    edge_masks = [(1 << u, 1 << v) for u, v in edges]
    return [
        min(sum(bool(bits & u) != bool(bits & v) for u, v in edge_masks)
            for bits in (tip_bits | (inside << n) for inside in range(1 << (n - 2))))
        for tip_bits in range(1 << n)
    ]


def character_counts(edges, root, n, denominator):
    """Fix the root to zero, using complement symmetry of the score."""
    adjacency = [[] for _ in range(2*n - 2)]
    for eid, (u, v) in enumerate(edges):
        adjacency[u].append((v, eid))
        adjacency[v].append((u, eid))
    paths = [0] * len(adjacency)

    def visit(vertex, parent):
        for child, eid in adjacency[vertex]:
            if child != parent:
                paths[child] = paths[vertex] | (1 << eid)
                visit(child, vertex)

    visit(root, -1)
    counts = [0] * (1 << n)
    weights = [(denominator - 1)**(len(edges) - k) for k in range(len(edges) + 1)]
    for mask in range(1 << len(edges)):
        tips = sum(((mask & path).bit_count() % 2) << i for i, path in enumerate(paths[:n]))
        counts[tips] += weights[mask.bit_count()]
    assert sum(counts) == denominator**len(edges)
    return counts


def verify_move(left, right, n):
    true = left[0], right[0]
    rival = left[1], right[1]
    true_edges, root = unrooted(true, n)
    rival_edges, _ = unrooted(rival, n)
    true_scores = graph_scores(true_edges, n)
    rival_scores = graph_scores(rival_edges, n)
    assert true_scores != rival_scores

    indicators = []
    for bits in range(1 << n):
        fr_true = fitch(true[0], bits)[1], fitch(true[1], bits)[1]
        fr_rival = fitch(rival[0], bits)[1], fitch(rival[1], bits)[1]
        old = not fr_true[0] & fr_true[1]
        new = not fr_rival[0] & fr_rival[1]
        assert true_scores[bits] == fitch(true, bits)[0]
        assert rival_scores[bits] == fitch(rival, bits)[0]
        assert rival_scores[bits] - true_scores[bits] == new - old
        indicators.append((old, new))

    for denominator in (100, 211):
        p = Q(1, denominator)
        counts = character_counts(true_edges, root, n, denominator)
        total = sum(counts)
        old = Q(sum(c * ind[0] for c, ind in zip(counts, indicators)), total)
        new = Q(sum(c * ind[1] for c, ind in zip(counts, indicators)), total)
        assert old <= Q(29, 25)*p
        assert new >= Q(8, 5)*p
        assert new - old >= Q(2, 5)*p
    return 1 << n


def main():
    check_constants()
    patterns = sum((
        verify_move((0, 0), moved(1, (), 2, 3), 4),
        verify_move(((0, 1), (0, 1)), moved(2, (3,), 4, 5), 6),
        verify_move(moved(0, (), 1, 2), moved(3, (), 4, 5), 6),
        verify_move(moved((0, 1), (2,), 3, 4), moved(5, (6,), 7, 8), 9),
    ))
    print(f"Checked exact constants and {patterns} leaf patterns across four graph pairs.")


if __name__ == "__main__":
    main()
