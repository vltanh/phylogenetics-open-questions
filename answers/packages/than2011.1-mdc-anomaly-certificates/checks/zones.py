"""Cross-check the compressed dynamic program and exact five-leaf sign tests."""

import json
import sys
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path

from coalescent import clades, node, pmf, trees
from verify import expand, expected, margins, nni

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from anomaly import axis, clade_costs, read_model, solve

REFERENCE = node(node(node(1, 2), node(3, 4)), 0)
RIVAL = node(node(node(1, 2), 4), node(0, 3))
OTHER = node(node(node(3, 4), 2), node(0, 1))
CANDIDATES = trees(tuple(range(5)))
NU = (0, 1, 3, 6)
POINTS = (F(0), F(1, 3), F(1, 2), F(1))


def model_from_tree(t, params):
    def nested(t):
        if isinstance(t, int):
            return str(t)
        return [nested(child) for child in t]

    return read_model(
        {
            "tree": nested(t),
            "survival": [
                [list(map(str, sorted(a))), str(q)] for a, q in params.items()
            ],
        }
    )


def check_recursion(t, params):
    model = model_from_tree(t, params)
    p = pmf(t, params)
    assert sum(p.values()) == 1 and min(p.values()) > 0
    weights = clade_costs(model)
    explicit = {}
    for mask, w in weights.items():
        target = frozenset(
            int(name) for i, name in enumerate(model.names) if mask & (1 << i)
        )
        explicit[target] = sum(
            v * (len(target) - 1 - sum(a <= target for a in clades(g)))
            for g, v in p.items()
        )
        assert w == explicit[target]
    scores = {tree: sum((explicit[a] for a in clades(tree)), F(0)) for tree in p}
    answer = solve(model, count_all=True)
    opt = min(scores.values())

    def tree_from_names(value):
        if isinstance(value, str):
            return int(value)
        return node(*(tree_from_names(v) for v in value))

    assert scores[tree_from_names(answer["one_optimum"])] == opt
    assert F(answer["reference_score"]) == scores[t]
    assert F(answer["best_score"]) == opt
    assert answer["optimum_count"] == sum(v == opt for v in scores.values())
    assert answer["strictly_better"] == sum(v < scores[t] for v in scores.values())
    assert answer["equal_to_reference"] == sum(v == scores[t] for v in scores.values())
    if nni(t):
        assert F(answer["least_nni_gap"]) == min(scores[u] - scores[t] for u in nni(t))
    return answer, p


def check_examples():
    for t in (
        0,
        node(0, 1),
        node(0, node(1, 2)),
        node(node(0, 1), node(2, 3)),
        node(node(node(node(1, 2), 3), 4), 0),
        node(node(node(1, 2), 3), node(0, 4)),
    ):
        params = {
            a: F(i + 2, i + 4)
            for i, a in enumerate(sorted(clades(t), key=sorted))
            if len(a) < max(map(len, clades(t)))
        }
        check_recursion(t, params)
    t = node(node(node(0, 1), 2), 3)
    for y, status in (
        (F(1, 4), "unique optimum"),
        (F(25, 78), "optimal tie"),
        (F(2, 3), "strict anomaly"),
    ):
        result, _ = check_recursion(
            t, {frozenset([0, 1]): y, frozenset([0, 1, 2]): F(9, 10)}
        )
        assert result["classification"] == status
    model = read_model(json.loads((ROOT / "examples/local.json").read_text()))
    result, p = check_recursion(REFERENCE, parameters(F(7, 10), F(99, 100), F(9, 10)))
    assert {**result, "one_optimum": None} == {
        **solve(model, True),
        "one_optimum": None,
    }
    assert result["strictly_better"] == result["optimum_count"] == 2
    assert result["equal_to_reference"] == 1
    check_block(p)
    print(
        "Full histories agree with the compressed state law, tie detection and split counts."
    )


def parameters(x, y, z):
    return {frozenset([1, 2]): x, frozenset([3, 4]): y, frozenset([1, 2, 3, 4]): z}


def check_block(base):
    block = node(0, 5)
    t = expand(REFERENCE, block)
    gamma = F(651578183, 60000000000)
    M = comb(5, 2)
    q = gamma / (4 * M)
    params = parameters(F(7, 10), F(99, 100), F(9, 10))
    params[frozenset([0, 5])] = q
    answer, p = check_recursion(t, params)
    residual = Counter(p)
    for g, v in base.items():
        residual[expand(g, block)] -= (1 - q) * v
    assert min(residual.values()) >= 0 and sum(residual.values()) == q
    for u in [t, expand(RIVAL, block), *nni(t)]:
        assert 0 <= expected(residual, u) <= q * M
    assert F(answer["least_nni_gap"]) >= gamma / 2
    assert expected(p, t) - expected(p, expand(RIVAL, block)) >= gamma / 2


def interpolation(samples):
    rows = [[x**r for r in NU] + [y] for x, y in zip(POINTS, samples, strict=True)]
    for i in range(len(NU)):
        assert rows[i][i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for j in range(len(NU)):
            if i != j:
                rows[j] = [
                    v - rows[j][i] * w for v, w in zip(rows[j], rows[i], strict=True)
                ]
    return [row[-1] for row in rows]


def controls(samples):
    out = []
    for corner in product((0, 1), repeat=2):
        d = interpolation([samples[*corner, z] for z in POINTS])
        out.extend(
            sum(
                c * F(comb(i, a), comb(6, a))
                for a, c in zip(NU, d, strict=True)
                if a <= i
            )
            for i in range(7)
        )
    return out


def check_bernstein():
    samples = {t: {} for t in CANDIDATES}
    first = node(node(node(1, 2), 0), node(3, 4))
    second = node(node(node(3, 4), 0), node(1, 2))
    for x, y, z in product((F(0), F(1)), (F(0), F(1)), POINTS):
        p = pmf(REFERENCE, parameters(x, y, z))
        f0 = expected(p, REFERENCE)
        for t in CANDIDATES:
            samples[t][x, y, z] = expected(p, t) - f0
        local, remote = margins(x, y, z)
        assert sorted(samples[t][x, y, z] for t in nni(REFERENCE)) == local
        assert samples[RIVAL][x, y, z] == remote
        assert samples[OTHER][x, y, z] == margins(y, x, z)[1]
        assert (
            samples[first][x, y, z]
            == (
                540
                - 540 * z
                - y * (90 * z + 120 * z**3)
                + x * (360 - 270 * z - 90 * z**3)
                + x * y * (60 + 108 * z - 20 * z**3 - 19 * z**6)
            )
            / 540
        )
    all_b = {t: controls(v) for t, v in samples.items()}
    for t, coeff in all_b.items():
        if t == REFERENCE:
            assert not any(coeff)
            continue
        if min(coeff) >= 0:
            assert max(coeff) > 0
            continue
        assert any(
            all(a >= b for a, b in zip(coeff, all_b[u], strict=True))
            for u in (first, second, RIVAL, OTHER)
        )
    print("Full five-leaf polynomial comparisons pass the tensor Bernstein screen.")


def check_species():
    for t in CANDIDATES:
        params = {a: F(3 + sum(1 << i for i in a), 37) for a in clades(t) if len(a) < 5}
        check_recursion(t, params)
    print(
        "Split optima and tie counts agree on every labeled five-leaf species topology."
    )


def check_frontiers():
    z = F(9, 10)
    for x, threshold, remote in (
        (F(1, 5), F(107130000, 236625793), False),
        (F(7, 10), F(2930970000, 2980320551), True),
    ):
        for order in (False, True):

            def test_point(u, v, q, reverse=order):
                a, b = (v, u) if reverse else (u, v)
                return check_recursion(REFERENCE, parameters(a, b, q))[0]

            middle = (x + threshold) / 2
            for left, right in [(x, middle), (middle, threshold), (middle, middle)]:
                assert test_point(left, right, z)["classification"] == "unique optimum"
            for step, expected_status in [
                (-1, "unique optimum"),
                (0, "optimal tie"),
                (1, "strict anomaly"),
            ]:
                at_stem = test_point(x, threshold, z + step * F(1, 1000000))
                assert at_stem["classification"] == expected_status
                local = F(at_stem["least_nni_gap"])
                assert (local > 0) - (local < 0) == (1 if remote else -step)
            for diff, status in (
                (-1, "unique optimum"),
                (0, "optimal tie"),
                (1, "strict anomaly"),
            ):
                y = threshold + diff * F(1, 1000000)
                result = test_point(x, y, z)
                assert result["classification"] == status
                gap = F(result["least_nni_gap"])
                if remote:
                    assert gap > 0
                else:
                    assert (gap > 0) - (gap < 0) == -diff
    print(
        "The local and nonlocal frontiers separate the exact tie and both adjacent regimes."
    )


def check_axis():
    for edge in ([1, 2], [3, 4], [1, 2, 3, 4]):
        params = parameters(F(7, 10), F(99, 100), F(9, 10))
        model = model_from_tree(REFERENCE, params)
        names = list(map(str, edge))
        data = axis(model, names)
        assert data["exponents"] == [comb(k, 2) for k in range(1, len(edge) + 1)]
        for z in (F(4, 7), F(17, 18), F(73, 79)):
            observed = Counter()
            for row in data["contrasts"]:
                value = sum(
                    F(c) * z**r
                    for r, c in zip(data["exponents"], row["coefficients"], strict=True)
                )
                observed[value] += row["multiplicity"]
            p = pmf(REFERENCE, {**params, frozenset(edge): z})
            m = expected(p, REFERENCE)
            assert observed == Counter(expected(p, t) - m for t in CANDIDATES)
            varied = replace(model, survival={**model.survival, model.mask(names): z})
            assert F(solve(varied)["improvement"]) == -min(observed)
    print(
        "Sparse edge polynomials reproduce exact scores away from the interpolation nodes."
    )


if __name__ == "__main__":
    check_examples()
    check_species()
    check_frontiers()
    check_bernstein()
    check_axis()
