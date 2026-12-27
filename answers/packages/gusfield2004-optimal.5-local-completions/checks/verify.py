"""Compare local completion with globally enumerated completions on toy binary inputs."""

from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from local_completion import (complete_cost, compress_runs, extends, from_ranking,
                              normalize, possible_conflicts, solve, star_matrix)


def exhaustive_rows(rows):
    """Assign missing cells by integer masks in row-major order."""
    for mask in range(1 << sum(row.count("?") for row in rows)):
        out = []
        for row in rows:
            s = []
            for b in row:
                if b == "?":
                    b = str(mask & 1)
                    mask >>= 1
                s.append(b)
            out.append("".join(s))
        yield out


def oracle(rows, root):
    """Literal four-gamete test with explicit breakpoint and witness search."""
    full = rows + [root]
    pairs = {}
    for i, j in combinations(range(len(root)), 2):
        by_pair = {}
        for r, row in enumerate(full):
            by_pair.setdefault(row[i] + row[j], set()).add(r)
        if len(by_pair) == 4:
            pairs[i, j] = [s for s in by_pair.values() if len(rows) not in s]
    pending = set(pairs)
    cost = 0
    while pending:
        seed = pending.pop()
        group = {seed}
        sites = set(seed)
        while True:
            neighbors = {e for e in pending if sites.intersection(e)}
            if not neighbors:
                break
            group.update(neighbors)
            pending.difference_update(neighbors)
            sites.update(v for e in neighbors for v in e)
        if not any(all(i <= t < j for i, j in group) for t in range(len(root))):
            return None
        if not any(all(s in pairs[e] for e in group) for s in pairs[seed]):
            return None
        cost += 1
    return cost


def color_order(n, edges):
    """Eliminate sources within color classes."""
    for c in product((0, 1), repeat=n):
        todo = set(range(n))
        rank = [0] * n
        while todo:
            removable = [v for v in todo if not any(
                (u, v) in edges and c[u] == c[v] for u in todo)]
            if not removable:
                break
            for v in removable:
                rank[v] = n - len(todo)
                todo.remove(v)
        if not todo:
            return c, rank
    return None


def check_reduction():
    for n in range(1, 5):
        pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
        for flags in product((False, True), repeat=len(pairs)):
            edges = {p for p, bit in zip(pairs, flags) if bit}
            answer = color_order(n, edges)
            partial = star_matrix(n, edges)
            root = "0" * (n + 1)
            if answer is not None:
                witness = from_ranking(*answer)
                assert all(extends(w, p) for w, p in zip(witness, partial, strict=True))
                assert oracle(witness, root) == complete_cost(witness) == 1
            if n <= 3:
                actual = solve(partial)
                assert (actual is None) == (answer is None)
                if actual is not None:
                    assert actual[0] == oracle(actual[1], root) == 1
                else:
                    for rows in exhaustive_rows(partial):
                        for bits in product("01", repeat=n + 1):
                            assert oracle(rows, "".join(bits)) is None
    assert color_order(3, {(i, j) for i in range(3) for j in range(3) if i != j}) is None
    assert color_order(3, {(0, 1), (1, 2), (2, 0)}) is not None


def global_check(rows, root):
    coded = normalize(rows, root)
    m = len(coded[0])
    union = set()
    best = None
    for candidate in exhaustive_rows(coded):
        union.update(
            (i, j)
            for i, j in combinations(range(m), 2)
            if {"01", "10", "11"} <= {r[i] + r[j] for r in candidate}
        )
        cost = oracle(candidate, "0" * m)
        assert cost == complete_cost(candidate)
        if cost is not None and (best is None or cost < best):
            best = cost
    potential = possible_conflicts(coded)
    assert union == {(i, j) for i, row in enumerate(potential) for j in row if i < j}

    answer = solve(rows, root)
    if best is None:
        assert answer is None
    else:
        cost, filled = answer
        assert len(filled) == len(rows)
        assert all(len(filled[i]) == len(row) for i, row in enumerate(rows))
        assert all(bit == "?" or filled[i][j] == bit
                   for i, row in enumerate(rows) for j, bit in enumerate(row))
        assert cost == best == complete_cost(normalize(filled, root))


def main():
    check_reduction()
    assert compress_runs(["0?0", "?11"]) == (["0", "1"], [0, 0, 0])
    assert compress_runs(["?10", "11?"])[1] == [0, 0, 1]
    assert solve(["", ""]) == (0, ["", ""])
    for bits in product("01?", repeat=9):
        rows = ["".join(bits[i:i+3]) for i in (0, 3, 6)]
        global_check(rows, "000")
    rng = Random(211)
    # Full two-site partial matrices with unordered distinct row patterns.
    pair_rows = ["".join(r) for r in product("01?", repeat=2)]
    for n in range(1, 5):
        for rows in combinations(pair_rows, n):
            global_check(rows, "00")

    none_count = nonzero_count = 0
    for _ in range(350):
        n, m = rng.randint(2, 6), rng.randint(2, 6)
        rows = ["".join(rng.choices("01?", weights=[4, 4, 1], k=m)) for _ in range(n)]
        if rng.randrange(2) == 0:
            rows[-1] = rows[0]
        if rng.randrange(3) == 0:
            rows = [r[0] + r for r in rows]
            m += 1
        root = "".join(rng.choices("01", k=m))
        global_check(rows, root)
        result = solve(rows, root)
        none_count += result is None
        nonzero_count += result is not None and result[0] > 0
    assert none_count > 0 and nonzero_count > 0

    # Separated duplicate columns straddle the only possible crossover.
    assert solve(["000", "010", "101", "111"]) is None
    assert solve(["00", "01", "10", "11"])[0] == 1

    # Hall's distinction matters when only two rows could witness three patterns.
    assert possible_conflicts(["??", "??", "00"]) == [set(), set()]

    # Interleaved components can be reconstructed independently.
    q = 20
    examples = []
    for i in range(q):
        for first, second in ("01", "10", "11", "?1"):
            row = ["0"] * (2 * q)
            row[i] = first
            row[i + q] = second
            examples.append("".join(row))
    cost, selected = solve(examples)
    assert cost == q == complete_cost(selected)

    # Normalization precedes run compression for an arbitrary known root.
    assert solve(["0?", "10", "01"], "10")[0] == 0
    print("Completion, possible-edge, reduction and ancestral-state checks passed.")


if __name__ == "__main__":
    main()
