"""Independent exponential oracle for small matrices and the graph family."""
from itertools import combinations, product
from repair import repair


def oracle(rows, rooted):
    m = len(rows[0]) if rows else 0
    strings = list(product((0, 1), repeat=m))
    options = []
    for row in rows:
        options.append([(h, j) for h in strings for j in strings if h <= j and
                        tuple(a if a == b else 2 for a, b in zip(h, j)) == row])
    for assignment in product(*options):
        haps = {h for pair in assignment for h in pair}
        if rooted:
            haps.add((0,) * m)
        if all(len({(h[i], h[j]) for h in haps}) < 4 for i, j in combinations(range(m), 2)):
            return True
    return False


def check_witness(rows, k, rooted, result):
    deleted, pairs = result
    assert len(deleted) <= k and pairs.keys() == set(range(len(rows))) - deleted
    haps = set()
    for r, (a, b) in pairs.items():
        assert tuple(x if x == y else 2 for x, y in zip(a, b)) == rows[r]
        haps.update((a, b))
    m = len(rows[0]) if rows else 0
    if rooted:
        haps.add((0,) * m)
    assert all(len({(h[i], h[j]) for h in haps}) < 4 for i, j in combinations(range(m), 2))


def main():
    matrices = graphs = 0
    for size in range(4):
        for rows in combinations(product(range(3), repeat=3), size):
            for rooted in (False, True):
                immediate = oracle(rows, rooted)
                for k in (0, 1):
                    expected = immediate or (k == 1 and any(oracle(rows[:r] + rows[r+1:], rooted)
                                                             for r in range(size)))
                    result = repair(rows, k, rooted)
                    assert (result is not None) == expected, (rows, k, rooted)
                    if result is not None:
                        check_witness(rows, k, rooted, result)
                    matrices += 1
    edges = tuple(combinations(range(4), 2))
    for mask in range(1 << len(edges)):
        graph = [e for i, e in enumerate(edges) if mask >> i & 1]
        rows = tuple(tuple(2 if v in e else 0 for v in range(4)) + (2,) for e in graph)
        minimum = min(sum(c[u] == c[v] for u, v in graph) for c in product((0, 1), repeat=4))
        for rooted in (True, False):
            for k in range(minimum + 1):
                result = repair(rows, k, rooted)
                assert (result is not None) == (k >= minimum)
                if result is not None:
                    check_witness(rows, k, rooted, result)
                graphs += 1
    print(f"{matrices} arbitrary-matrix budget/root checks; {graphs} graph budget/root checks")


if __name__ == "__main__":
    main()
