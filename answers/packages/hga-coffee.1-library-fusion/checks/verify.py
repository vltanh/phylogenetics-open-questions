"""Literal whole-alignment and exhaustive profile-chain checks."""

from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from random import Random
import json
import subprocess
import sys

from library import normalized, pair_alignment, read_segment
from optimize import endpoint_scores, execute, maximal_chain, maximize, oracle, robust


def chains(m, n):
    for k in range(min(m, n) + 1):
        for left in combinations(range(m), k):
            for right in combinations(range(n), k):
                yield tuple(zip(left, right))


def direct(spec, alignment, blend):
    numerator = denominator = Q(0)
    labels = tuple(spec["rows"])
    index = {label: i for i, label in enumerate(labels)}
    for item in spec["library"]:
        a, b = (index[label] for label in item["rows"])
        w = Q(item.get("weight", 1))
        projected = [(c[a], c[b]) for c in alignment if c[a] or c[b]]
        denominator += w * len(projected)
        support = []
        for key in ("global", "local"):
            records = item[key]
            total, count = Q(0), Q(0)
            for record in records:
                mass = Q(record.get("mass", 1))
                total += mass
                count += mass * len(set(projected) & {tuple(e) for e in record["matches"]})
            support.append(count / total)
        numerator += w * ((1 - blend) * support[0] + blend * support[1])
    return numerator / denominator


def random_spec(rng, n, width):
    names = tuple(str(i) for i in range(n))
    occupied = [set(rng.sample(range(width), rng.randint(1, width))) for _ in names]
    common = sorted(set.union(*occupied))
    rows = {k: "".join(k if c in selected else "-" for c in common) for k, selected in zip(names, occupied)}
    lengths = {k: len(s) for k, s in zip(names, occupied)}
    lo, hi = sorted(rng.sample(range(len(common) + 1), 2))
    spec = {"rows": rows, "left": list(names[:rng.randint(1, n - 1)]), "window": [lo, hi], "library": []}
    for a, b in combinations(names, 2):
        item = {"rows": [a, b], "weight": Q(rng.randrange(1, 7), rng.randrange(1, 7))}
        for channel in ("global", "local"):
            records = []
            for _ in range(rng.randrange(1, 5)):
                count = rng.randrange(min(lengths[a], lengths[b]) + 1)
                x = sorted(rng.sample(range(1, lengths[a] + 1), count))
                y = sorted(rng.sample(range(1, lengths[b] + 1), count))
                records.append({"mass": Q(rng.randrange(1, 8), rng.randrange(1, 5)), "matches": list(zip(x, y))})
            item[channel] = records
        spec["library"].append(item)
    return spec


def random_tests():
    rng = Random(6720)
    checked_chains = 0
    for _ in range(150):
        spec = random_spec(rng, rng.randint(2, 5), rng.randint(3, 7))
        instance = read_segment(spec)
        low, high = sorted((Q(rng.randrange(9), 8), Q(rng.randrange(9), 8)))
        mid = (low + high) / 2
        values = {}
        for chain in chains(len(instance.left), len(instance.right)):
            alignment = instance.alignment(chain)
            reconstructed = instance.render(chain)
            assert {key: row.replace("-", "") for key, row in reconstructed.items()} == {
                key: row.replace("-", "") for key, row in spec["rows"].items()}
            expect = tuple(direct(spec, alignment, t) for t in (low, mid, high))
            a, b = endpoint_scores(instance, chain, low, high)
            assert (a, (a + b) / 2, b) == expect
            values[chain] = expect
            checked_chains += 1
        for k, t in enumerate((low, mid, high)):
            optimum, chain = maximize(instance, t)
            assert optimum == values[chain][k] == max(v[k] for v in values.values())
            excess, _ = oracle(instance, t, optimum)
            assert excess == 0
        exact = max(min(v[0], v[2]) for v in values.values())
        for budget in (0, 1, 3, None):
            outcome = robust(instance, low, high, budget)
            assert outcome.lower == min(values[outcome.pairs][k] for k in (0, 2))
            assert outcome.lower <= exact <= outcome.upper
            before = values[instance.previous]
            if outcome.endpoint_dominance:
                for k in (0, 1, 2):
                    assert values[outcome.pairs][k] >= before[k]
        assert outcome.lower == exact == outcome.upper
    return checked_chains


def nested_channel(weights, offset):
    total = max(weights)
    entries = []
    previous = 0
    for cutoff in sorted(set(weights)):
        matches = [[i, 2 * i - 1 + offset] for i, value in enumerate(weights, 1) if value >= cutoff]
        entries.append({"mass": Q(cutoff - previous, total), "matches": matches})
        previous = cutoff
    return entries


def partition_instance(weights):
    n = len(weights)
    return read_segment({"rows": {"a": "A-" * n, "b": "B" * (2 * n)}, "left": ["a"],
                         "library": [{"rows": ["a", "b"], "global": nested_channel(weights, 0),
                                      "local": nested_channel(weights, 1)}]})


def hard_family():
    number = 0
    for n in range(1, 5):
        for weights in product(range(1, 4), repeat=n):
            instance = partition_instance(weights)
            optimum = max(min(s, sum(weights) - s)
                          for size in range(n + 1) for part in combinations(weights, size)
                          for s in [sum(part)])
            target = Q(optimum, max(weights) * 2 * n)
            result = robust(instance, Q(0), Q(1), None)
            assert result.lower == target == result.upper
            number += 1
    impossible = robust(partition_instance((1, 2)), Q(0), Q(1), 0)
    assert impossible.lower <= Q(1, 8) < impossible.upper == Q(3, 16)
    return number


def pair_source_tests():
    alph = ("", "X", "Y", "XY", "YXY", "XXYX")
    checked = 0
    for x, y, local in product(alph, alph, (False, True)):
        def score(M):
            if M and local:
                a, b = M[0]
                c, d = M[-1]
                length = c - a + d - b + 2
            elif local:
                return 0
            else:
                length = len(x) + len(y)
            return sum(2 if x[i] == y[j] else -3 for i, j in M) - 2 * (length - 2 * len(M))
        inferred = tuple((i - 1, j - 1) for i, j in pair_alignment(x, y, local))
        assert score(inferred) == max(score(chain) for chain in chains(len(x), len(y)))
        checked += 1
    original = [{"mass": 3, "matches": [(1, 1)]}, {"mass": 1, "matches": [(1, 2)]}]
    split = [{"mass": 2, "matches": [(1, 1)]}, {"mass": 1, "matches": [(1, 1)]}, original[1]]
    assert normalized(original, 1, 2) == normalized(split, 1, 2)
    return checked


def example():
    path = Path(__file__).with_name("ratio-example.json")
    raw = json.loads(path.read_text())
    problem = read_segment(raw)
    _, additive = maximal_chain(len(problem.left), len(problem.right),
                                lambda i, j: problem.cells[i][j].mix(Q(1, 2)))
    assert problem.components(additive).mix(Q(1, 2)) == Q(1, 2)
    new = execute(raw, Q(1, 2), Q(1, 2), None)
    assert new["incumbent_endpoints"] == ["1/8", "1/8"] and new["lower"] == "3/20"
    assert new["profile_matches"] == [(1, 1), (2, 2)]
    process = subprocess.run([sys.executable, str(path.with_name("optimize.py")), str(path)],
                             check=True, capture_output=True, text=True)
    assert json.loads(json.dumps(new)) == json.loads(process.stdout)

    raw_fusion = json.loads(path.with_name("fusion-example.json").read_text())
    fusion = read_segment(raw_fusion)
    target = ((0, 0), (1, 1), (2, 2))
    for t in (Q(0), Q(1)):
        best, single = maximize(fusion, t)
        assert single != target and best == Q(1, 2)
    mix, chosen = maximize(fusion, Q(1, 2))
    assert (mix, chosen) == (Q(1, 3), target)
    protected = robust(fusion, Q(1, 3), Q(2, 3), None)
    assert protected.lower == protected.upper == Q(1, 3)
    assert protected.pairs == target and protected.endpoint_dominance


if __name__ == "__main__":
    print(f"Checked {pair_source_tests()} pairwise alignment sources and normalization invariance")
    print(f"Compared 150 randomized windows and {random_tests()} chains with literal weighted projections")
    print(f"Verified the normalized PARTITION construction on {hard_family()} families")
    example()
    print("Verified strict numerator/ratio disagreement, complementary-library recovery and command-line output")
