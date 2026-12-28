"""Compare the cubic reconstruction, exhaustive predicates and Lean count program."""

from argparse import ArgumentParser
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import subprocess

from anchor import clusters, infer, read_votes, refine
from independent_graft import distances, pairings, topology, trees
from infer import internal_splits, transformed_table


def powerset_fit(n, r, wins):
    members = set(range(n)) - {r}
    parts = set()
    for size in range(1, n):
        for p in combinations(sorted(members), size):
            if all(wins[tuple(sorted((a, y, z, r)))] == {a, y}
                   for a, y in permutations(p, 2) for z in members.difference(p)):
                parts.add(frozenset(p))
    return parts


def variants(a, b, c, d):
    return ((a, b, c, d), (b, a, c, d), (a, b, d, c), (b, a, d, c),
            (c, d, a, b), (d, c, a, b), (c, d, b, a), (d, c, b, a))


def make_case(n, r, table, m, rng):
    data = {"taxa": list(range(n)), "quartets": []}
    counts = {}
    wins = {}
    exact = {}
    for q, row in table.items():
        assert sum(row) == m and r in q
        wins[q] = exact[q] = None
        for i, (x, y) in enumerate(pairings(q)):
            for key in variants(*x, *y):
                counts[key] = row[i]
            j, k = (row[t] for t in range(3) if t != i)
            if (3*j - m) * (3*k - m) > 0:
                assert wins[q] is None
                wins[q] = frozenset(y if r in x else x)
                if j == k:
                    exact[q] = wins[q]
        scrambled = rng.sample(q, 4)
        data["quartets"].append({"taxa": scrambled,
                                 "counts": [counts[x+y] for x, y in pairings(scrambled)]})
    _, weights = transformed_table(data, "plugin", r)
    for line, truth in ((True, exact), (False, wins)):
        votes = read_votes(weights, r, line)
        assert votes == truth
        parts = clusters(n, r, votes)
        assert parts == powerset_fit(n, r, truth)
        binary = refine(parts)
        assert parts <= binary and len(binary) == 2*n - 3
        assert all(x <= y or y <= x or x.isdisjoint(y) for x, y in combinations(binary, 2))
    return counts, parts


def fixture(n, r, m, counts, parts):
    vals = ",".join(str(counts.get(q, 0)) for q in product(range(n), repeat=4))
    sides = parts | {frozenset(range(n)) - part for part in parts}
    masks = sorted(sum(1 << i for i in p) for p in sides)
    return " ".join(map(str, (n, r, m, vals, *masks))) + "\n"


def row_for(x, anomaly):
    return tuple((2 if i == x else 4) if anomaly else (6 if i == x else 2)
                 for i in range(3))


def binary_cases(rng):
    for n in range(4, 7):
        for k, edges in enumerate(trees(n)):
            d = distances(edges, n)
            splits = internal_splits(edges, n)
            for r in range(n):
                rows = {q: row_for(topology(d, q), (k + sum(q)) % 2)
                        for q in combinations(range(n), 4) if r in q}
                counts, parts = make_case(n, r, rows, 10, rng)
                goal = {frozenset(s if r not in s else set(range(n)).difference(s))
                        for s in splits}
                assert {p for p in parts if 1 < len(p) < n - 1} == goal
                if n < 6 or k % 7 == 0:
                    yield fixture(n, r, 10, counts, parts)


def counts_and_ties(rng):
    for m in range(1, 13):
        for i in range(m + 1):
            for j in range(m - i + 1):
                r = rng.randrange(4)
                row = (i, j, m - i - j)
                c, p = make_case(4, r, {(0, 1, 2, 3): row}, m, rng)
                yield fixture(4, r, m, c, p)
    for n in range(5, 9):
        # Arbitrary off-line answers away from an imposed bridge.
        A = frozenset(range(n // 2))
        for r in range(n):
            rows = {}
            for q in combinations(range(n), 4):
                if r not in q:
                    continue
                if len(A.intersection(q)) == 2:
                    i = next(i for i, (x, y) in enumerate(pairings(q))
                             if set(x) <= A or set(y) <= A)
                    rows[q] = row_for(i, True)
                else:
                    rows[q] = rng.sample([2, 3, 5], 3)
            c, p = make_case(n, r, rows, 10, rng)
            assert (A if r not in A else frozenset(range(n)) - A) in p
            yield fixture(n, r, 10, c, p)
        for k in range(40):
            r = rng.randrange(n)
            qs = [q for q in combinations(range(n), 4) if r in q]
            rows = {}
            for q in qs:
                i, j = sorted(rng.choices(range(13), k=2)) if k else (4, 8)
                rows[q] = (i, j-i, 12-j)
            c, p = make_case(n, r, rows, 12, rng)
            if k == 0:
                assert all(len(s) in (1, n-1) for s in p)
            if k < 6:
                yield fixture(n, r, 12, c, p)


def input_checks():
    names = ["O'Brien", "a", "b", "c", "d"]
    rows = [{"taxa": q, "cf": ["1/5", "2/5", "2/5"]}
            for q in combinations(names, 4) if names[0] in q]
    case = {"taxa": names, "quartets": rows}
    assert "'O''Brien'" in infer(case)["tree"]
    assert infer(case)["tree"] == infer(case, line=True)["tree"]
    for bad in (rows[1:], rows + [rows[0]], [dict(rows[0], cf=[1,1,1]), *rows[1:]],
                [dict(rows[0], counts=[0,0,0]), *rows[1:]],
                [dict(rows[0], counts=[-1,1,1]), *rows[1:]]):
        try:
            infer(dict(case, quartets=bad))
        except ValueError:
            pass
        else:
            raise AssertionError("Malformed data accepted")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="Compare with Lean countStart")
    args = parser.parse_args()
    rng = Random(42)
    input_checks()
    rows = "".join(counts_and_ties(rng)) + "".join(binary_cases(rng))
    print("PASS reference-only counts, permutations, anomalies, ties, incompatible and binary trees")
    if args.lean:
        lean = Path(__file__).resolve().parents[1] / "lean"
        subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                        "--run", "scripts/StartSmoke.lean"],
                       cwd=lean, input=rows, check=True, text=True)


if __name__ == "__main__":
    main()
