"""Independent exhaustive checks for whole-motif assembly."""

from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import subprocess
import sys

from motifs import Bundle, Q, Run, exact_diagonals, execute, maximal_runs, solve


def expand(runs):
    return {(run.x + k, run.y + k) for run in runs for k in range(run.length)}


def compatible(pairs):
    ordered = sorted(pairs)
    return all(x < a and y < b for (x, y), (a, b) in zip(ordered, ordered[1:]))


def order_matchings(n, m):
    for k in range(min(n, m) + 1):
        for x in combinations(range(1, n + 1), k):
            for y in combinations(range(1, m + 1), k):
                yield set(zip(x, y))


def direct_value(bundles, pairs):
    return sum((bundle.weight for bundle in bundles if expand(bundle.runs) <= pairs), Q(0))


def brute(n, m, bundles):
    return max(direct_value(bundles, pairs) for pairs in order_matchings(n, m))


def graph_bundles(edges):
    bundles = []
    for i, j in edges:
        for a in (0, 1):
            pairs = ((i, 3 * i - 2 + a), (j, 3 * j - 1 - a))
            bundles.append(Bundle(str((i, j, a)), maximal_runs(pairs), Q(1)))
    return bundles


def random_tests():
    rng = Random(301174)
    for _ in range(600):
        n, m = rng.randint(1, 7), rng.randint(1, 7)
        bundles = []
        for j in range(rng.randrange(16)):
            x, y = rng.randint(1, n), rng.randint(1, m)
            length = rng.randint(1, min(n - x + 1, m - y + 1))
            bundles.append(Bundle(str(j), (Run(x, y, length),), Q(rng.randrange(14), rng.randint(1, 9))))
        direct = brute(n, m, bundles)
        lower, upper, witness, _ = solve(bundles)
        pairs = expand(witness)
        assert compatible(pairs)
        assert direct == upper == lower == direct_value(bundles, pairs)
    for _ in range(350):
        n, m = rng.randint(1, 7), rng.randint(1, 7)
        bundles = []
        for j in range(rng.randrange(14)):
            size = rng.randint(1, min(n, m))
            x = sorted(rng.sample(range(1, n + 1), size))
            y = sorted(rng.sample(range(1, m + 1), size))
            bundles.append(Bundle(str(j), maximal_runs(zip(x, y)), Q(rng.randrange(12), rng.randint(1, 5))))
        direct = brute(n, m, bundles)
        lower, upper, witness, _ = solve(bundles)
        pairs = expand(witness)
        assert compatible(pairs)
        assert lower == direct_value(bundles, pairs)
        assert lower <= direct <= upper
        relaxed = [Bundle(b.label, (run,), b.weight * run.length / sum(r.length for r in b.runs))
                   for b in bundles for run in b.runs]
        assert upper == brute(n, m, relaxed)


def cut_tests():
    checks = 0
    for n in range(1, 5):
        possible = list(combinations(range(1, n + 1), 2))
        for mask in product((False, True), repeat=len(possible)):
            edges = [edge for include, edge in zip(mask, possible) if include]
            bundles = graph_bundles(edges)
            cut = max(sum(labels[i - 1] != labels[j - 1] for i, j in edges)
                      for labels in product((False, True), repeat=n))
            assert brute(n, 3 * n, bundles) == cut
            checks += 1
    triangle = graph_bundles([(1, 2), (1, 3), (2, 3)])
    assert solve(triangle)[1] == 3 and brute(3, 9, triangle) == 2
    return checks


def example_test():
    here = Path(__file__).parent
    supplied = json.loads((here / "example.json").read_text())
    report = execute(supplied)
    assert report["lower"] == report["upper"] == "8"
    assert report["matched_runs"] == [[1, 1, 5]]
    assert report["kept_bundles"] == ["first", "second"]
    expected = {}
    for profile in supplied["profiles"]:
        expected.update({name: row.replace("-", "") for name, row in profile.items()})
    assert {name: row.replace("-", "") for name, row in report["alignment"].items()} == expected
    for profile in supplied["profiles"]:
        merged = report["alignment"]
        occupied = [i for i in range(len(next(iter(merged.values()))))
                    if any(merged[name][i] != "-" for name in profile)]
        assert {name: "".join(merged[name][i] for i in occupied) for name in profile} == profile
    aligned = {name: [k for k, c in enumerate(row) if c != "-"]
               for name, row in report["alignment"].items()}
    for bundle in supplied["bundles"][:2]:
        for column in bundle["columns"]:
            assert len({aligned[name][index - 1] for name, index in column.items()}) == 1
    completed = subprocess.run([sys.executable, str(here / "motifs.py"), str(here / "example.json")],
                               check=True, capture_output=True, text=True)
    assert json.loads(completed.stdout) == report

    same = {"shape": [10**12, 10**12], "bundles": [
        {"id": "A", "run": [10, 10, 10**12 - 10], "weight": 5},
        {"id": "B", "run": [18, 18, 3], "weight": 2},
        {"id": "C", "run": [18, 19, 3], "weight": 6},
    ]}
    huge = execute(same)
    assert huge["matched_runs"] == [[10, 10, 10**12 - 10]]
    assert huge["lower"] == huge["upper"] == "7"
    zero, no_trace = exact_diagonals(((Run(1, 1, 1), Q(0)),))
    assert zero == 0 and no_trace == ()


if __name__ == "__main__":
    random_tests()
    print("Checked 600 contiguous and 350 gapped bundle instances against all monotone matchings")
    print(f"Checked the two-pair Max-Cut reduction for {cut_tests()} simple graphs")
    example_test()
    print("Checked merged motif columns, subprocess output, and a trillion-column implicit input")
