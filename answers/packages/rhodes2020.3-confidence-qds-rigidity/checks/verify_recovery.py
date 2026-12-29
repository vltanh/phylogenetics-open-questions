"""Compare weighted decoding against explicit unrooted tree enumeration."""

from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import sys

from verify import binary_trees, caterpillar, displayed_quartets, qds

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from confidence_qds import infer, neighbor_join, parse, scores, qds as matrix


def codes(table):
    return {a: a.index(split[0][1]) - 1 for a, split in table.items()}


def loss(y, z, keys):
    return sum(y[a][1] for a in keys if y[a][0] != z[a])


def check_graphs():
    rng = Random(123)
    for n in (4, 5, 6):
        trees = list(binary_trees(n))
        tables = [displayed_quartets(n, t) for t in trees]
        all_codes = [codes(t) for t in tables]
        for table, truth in zip(tables, all_codes):
            w = {a: F(rng.randint(1, 100), rng.randint(1, 8)) for a in truth}
            y = {a: (q, w[a]) for a, q in truth.items()}
            for target in truth:
                s = scores(n, y, target)
                assert min(s) == 0 and s.count(0) == 1 and s[truth[target]] == 0
            d = matrix(n, truth)
            assert all(d[u][v] == x for (u, v), x in
                       qds(n, table, dict.fromkeys(table, 1)).items())
            assert displayed_quartets(n, neighbor_join(d)) == table
        for _ in range(8):
            y = {a: (rng.randrange(3), F(rng.randrange(12), rng.randint(1, 7)))
                 for a in tables[0]}
            for target in y:
                keys = [a for a in y if len(set(a).intersection(target)) >= 3]
                oracle = [min(loss(y, z, keys) for z in all_codes if z[target] == q)
                          for q in range(3)]
                assert scores(n, y, target) == oracle
    # Every single substitution on every binary six-taxon topology.
    for z in all_codes:
        y = {a: (q, 1) for a, q in z.items()}
        for a, q in z.items():
            for r in range(3):
                if q == r:
                    continue
                y[a] = (r, 1)
                for t, u in z.items():
                    s = scores(6, y, t)
                    assert s[u] <= 1 < min(v for i, v in enumerate(s) if i != u)
                y[a] = (q, 1)


def check_threshold():
    for n in range(4, 11):
        k = n - 3
        order = list(range(n))
        q = codes(displayed_quartets(n, caterpillar(order)))
        r = codes(displayed_quartets(n, caterpillar(order[:k] + order[k:][::-1])))
        changed = [a for a in q if q[a] != r[a]]
        assert changed == [(i, k, k + 1, k + 2) for i in range(k)]
        y = {a: (r[a] if a in changed[:k // 2] else q[a], 1) for a in q}
        assert loss(y, q, q) == k // 2 and loss(y, r, q) == k - k // 2
    # Every report on five labels, including ties and zero confidence.
    n = 5
    keys = list(combinations(range(n), 4))
    t = keys[0]
    for weights in [(1, 1, 1, 1, 1), (0, 1, 2, 4, 8), (2, 0, 4, 5, 7),
                    (1, 3, 4, 4, 4), (F(2, 7), F(3, 5), 4, 8, 1)]:
        second = min(sorted(scores(n, dict(zip(keys, zip(y, weights))), t))[1]
                     for y in product(range(3), repeat=len(keys)))
        assert second == max(weights[0], min(weights[1:]))


def check_example():
    data = json.loads((ROOT / "examples/conflict.json").read_text())
    given = [r["pairs"] for r in data["reports"]]
    trees = [codes(displayed_quartets(5, t)) for t in binary_trees(5)]
    for direct, other, expected in [(1, 3, 0), (3, 1, 1), (0, 3, 0), (3, 0, 1)]:
        data["reports"][0]["confidence"] = direct
        data["reports"][1]["confidence"] = other
        assert given == [r["pairs"] for r in data["reports"]]
        result = infer(data)
        assert result["unique_weighted_optimum_certified"]
        assert result["quartets"][0]["resolution"] == expected
        y = parse(data)[1]
        opt = sorted(loss(y, z, y) for z in trees)
        assert opt[0] == F(result["decoded_loss"]) == min(direct, other)
        assert opt[1] >= F(result["alternative_lower_bound"]) == max(direct, other)
    data["reports"][1]["confidence"] = 3
    assert not infer(data)["unique_weighted_optimum_certified"]
    missing = deepcopy(data)
    missing["reports"].pop(0)
    assert infer(missing)["unique_weighted_optimum_certified"]
    missing["reports"].clear()
    assert not infer(missing)["unique_weighted_optimum_certified"]
    for bad in ("-0.01", "1/0", "NaN", "Infinity", True):
        data["reports"][0]["confidence"] = bad
        try:
            parse(data)
        except (ValueError, ZeroDivisionError):
            continue
        raise AssertionError(bad)
    data["reports"][0]["confidence"] = "1/7"
    assert infer(data)["decoded_loss"] == "1/7"
    data["reports"].append(data["reports"][0])
    try:
        parse(data)
    except ValueError:
        return
    raise AssertionError("Accepted duplicate quartet")


if __name__ == "__main__":
    check_graphs()
    check_threshold()
    check_example()
    print("Tree enumeration, weighted scores, thresholds and certificates passed.")
