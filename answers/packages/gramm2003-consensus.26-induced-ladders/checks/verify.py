"""Cross-check the induced ladder reductions and earliest-finish algorithm."""

from bisect import bisect_left
from functools import cache
from itertools import combinations, product


def pattern(blocks):
    edges = set()
    size = 0
    for rungs, parallel in blocks:
        for i in range(rungs):
            j = rungs + i if parallel else 2 * rungs - 1 - i
            edges.add((size + i, size + j))
        size += 2 * rungs
    return size, edges


def reduction(n, edges, parallel):
    return 2 * n, set(edges) | {
        (i, n + (i if parallel else n - 1 - i)) for i in range(n)
    }


def is_induced(images, expected, host):
    return all(((u, v) in expected) == ((images[u], images[v]) in host)
               for u, v in combinations(range(len(images)), 2))


def brute_aps(n, host, blocks):
    size, expected = pattern(blocks)
    return any(is_induced(images, expected, host) for images in combinations(range(n), size))


def earliest_ladder(n, edges, start, rungs, parallel):
    best = None
    ordered = sorted(edges, reverse=not parallel)
    for cut in range(start + 1, n):
        scan = [(i, j) for i, j in ordered if start <= i < cut <= j]
        tails, tail_indices, prev = [], [], []
        for index, (_, end) in enumerate(scan):
            at = bisect_left(tails, end)
            prev.append(tail_indices[at - 1] if at else None)
            if at == len(tails):
                tails.append(end)
                tail_indices.append(index)
            else:
                tails[at] = end
                tail_indices[at] = index
        if len(tails) < rungs or (best is not None and tails[rungs - 1] >= best[-1]):
            continue
        index = tail_indices[rungs - 1]
        vertices = []
        while index is not None:
            vertices.extend(scan[index])
            index = prev[index]
        best = tuple(sorted(vertices))
    return best


def greedy_aps(n, host, blocks):
    start = 0
    output = []
    for rungs, parallel in blocks:
        found = earliest_ladder(n, host, start, rungs, parallel)
        if found is None:
            return None
        output.extend(found)
        start = found[-1] + 1
    return tuple(output)


@cache
def matchings(vertices):
    if not vertices:
        return (frozenset(),)
    i, *rest = vertices
    choices = list(matchings(tuple(rest)))
    for j in rest:
        for tail in matchings(tuple(k for k in rest if k != j)):
            choices.append(tail | {(i, j)})
    return tuple(choices)


@cache
def patterns(rungs):
    if not rungs:
        return ((),)
    return tuple(((take, direction),) + suffix
                 for take, direction in product(range(1, rungs + 1), (False, True))
                 for suffix in patterns(rungs - take))


def check_reduction():
    checked = 0
    for n in range(5):
        possible = list(combinations(range(n), 2))
        for flags in product((False, True), repeat=len(possible)):
            edges = {pair for pair, flag in zip(possible, flags) if flag}
            for r in range(1, n + 2):
                expected = any(
                    all(pair not in edges for pair in combinations(vertices, 2))
                    for vertices in combinations(range(n), r)
                )
                for parallel in (False, True):
                    host_size, host = reduction(n, edges, parallel)
                    assert {v for edge in host for v in edge} == set(range(host_size))
                    assert brute_aps(host_size, host, ((r, parallel),)) == expected
                    checked += 1
    print(f"{checked} independent-set/induced-embedding reduction cases")


def check_matching_hosts():
    checked = 0
    for n in range(9):
        for host in matchings(tuple(range(n))):
            for rung_count in range(n // 2 + 1):
                for blocks in patterns(rung_count):
                    expected = brute_aps(n, host, blocks)
                    found = greedy_aps(n, host, blocks)
                    assert (found is not None) == expected, (n, host, blocks, found)
                    if found is not None:
                        length, edges = pattern(blocks)
                        assert len(found) == length
                        assert all(i < j for i, j in zip(found, found[1:]))
                        assert is_induced(found, edges, host)
                    checked += 1
    print(f"{checked} block-pattern/matching-host comparisons")


if __name__ == "__main__":
    check_reduction()
    check_matching_hosts()
