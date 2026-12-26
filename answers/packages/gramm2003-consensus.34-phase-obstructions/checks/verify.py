"""Independent exponential oracle for small matrices and the graph family."""
import sys
from itertools import combinations, combinations_with_replacement, product
from random import Random
from repair import repair, repair_plans, minimal_conflict, overlap, resolve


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
    assert set(deleted) <= set(range(len(rows)))
    assert len(deleted) <= k and pairs.keys() == set(range(len(rows))) - deleted
    haps = set()
    for r, (a, b) in pairs.items():
        assert len(a) == len(b) == len(rows[r]) and set(a + b) <= {0, 1}
        assert tuple(x if x == y else 2 for x, y in zip(a, b)) == rows[r]
        haps.update((a, b))
    m = len(rows[0]) if rows else 0
    if rooted:
        haps.add((0,) * m)
    assert all(len({(h[i], h[j]) for h in haps}) < 4 for i, j in combinations(range(m), 2))


def compare(rows, budget, rooted, expected):
    for solver in (repair, repair_plans):
        answer = solver(rows, budget, rooted)
        assert (answer is not None) == expected, (solver.__name__, rows, budget, rooted)
        if answer is not None:
            check_witness(rows, budget, rooted, answer)


def check_core(rows, rooted):
    kept = frozenset(range(len(rows)))
    core = minimal_conflict(rows, kept, rooted)
    assert core and core <= kept
    assert len(core) <= max(4, 3 * overlap(rows)), rows
    restricted = tuple(rows[r] for r in sorted(core))
    assert not oracle(restricted, rooted)
    for i in range(len(restricted)):
        assert oracle(restricted[:i] + restricted[i+1:], rooted)


def further_checks():
    rng = Random(684)
    for n in (5, 7, 13):
        rows = tuple(tuple(2 if j in (i, (i + 1) % n) else 0 for j in range(n)) + (2,)
                     for i in range(n))
        assert overlap(rows) == n
        for rooted in (False, True):
            assert resolve(rows, range(n), rooted) is None
            assert minimal_conflict(rows, range(n), rooted) == frozenset(range(n))
            check_witness(rows, 1, rooted, repair(rows, 1, rooted))

    star = ((2, 2, 2), (1, 0, 0), (0, 1, 0), (0, 0, 1))
    for rooted in (True, False):
        assert overlap(star) == 1
        assert minimal_conflict(star, range(4), rooted) == frozenset(range(4))
        check_core(star, rooted)
        rows = (star[0],) * 3 + star[1:] * 2
        compare(rows, 1, rooted, False)
        compare(rows, 2, rooted, True)
        wide = ((2,) * 32, (2,) * 24 + (0,) * 8,
                (2,) * 8 + (0,) * 24, (0,) * 32) * 6
        assert overlap(wide) == 3
        check_witness(wide, 0, rooted, repair(wide, 0, rooted))

    for _ in range(450):
        width = rng.randrange(2, 6)
        n = rng.randrange(1, 7)
        source = [tuple(rng.choices((0, 1, 2), weights=(4, 2, 5), k=width))
                  for _ in range(n)]
        rows = tuple(rng.choice(source) if rng.randrange(4) == 0 else row for row in source)
        if sum(max(0, row.count(2) - 1) for row in rows) > 9:
            continue
        for rooted in (True, False):
            fit = False
            for k in range(min(n, 2) + 1):
                fit = fit or any(oracle(tuple(rows[i] for i in kept), rooted)
                                 for kept in combinations(range(n), n - k))
                if k == 0 and not fit:
                    check_core(rows, rooted)
                compare(rows, k, rooted, fit)
    print("Overlap, minimality, odd cycles, multiplicities and seeded deletion tests passed.")


def exhaustive():
    # Multisets retain distinct positions for duplicated rows.
    for rooted in (False, True):
        optimum = {(): 0}
        for n in range(1, 5):
            for rows in combinations_with_replacement(product(range(3), repeat=3), n):
                fit = oracle(rows, rooted)
                cost = 0 if fit else 1 + min(optimum[rows[:r] + rows[r+1:]] for r in range(n))
                optimum[rows] = cost
                if not fit:
                    check_core(rows, rooted)
                    compare(rows, cost - 1, rooted, False)
                compare(rows, cost, rooted, True)
    print("Exhaustive multiset comparison passed.")


def main():
    matrices = graphs = 0
    for size in range(4):
        for rows in combinations(product(range(3), repeat=3), size):
            for rooted in (False, True):
                immediate = oracle(rows, rooted)
                for k in (0, 1):
                    expected = immediate or (k == 1 and any(oracle(rows[:r] + rows[r+1:], rooted)
                                                             for r in range(size)))
                    compare(rows, k, rooted, expected)
                    matrices += 1
    edges = tuple(combinations(range(4), 2))
    for mask in range(1 << len(edges)):
        graph = [e for i, e in enumerate(edges) if mask >> i & 1]
        rows = tuple(tuple(2 if v in e else 0 for v in range(4)) + (2,) for e in graph)
        minimum = min(sum(c[u] == c[v] for u, v in graph) for c in product((0, 1), repeat=4))
        for rooted in (True, False):
            for k in range(minimum + 1):
                compare(rows, k, rooted, k >= minimum)
                graphs += 1
    print(f"{matrices} arbitrary-matrix budget/root checks and {graphs} graph budget/root checks")


if __name__ == "__main__":
    main()
    further_checks()
    if "--exhaustive" in sys.argv:
        exhaustive()
