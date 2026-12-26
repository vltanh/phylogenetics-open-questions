"""Direct rational five-column GLS, metric witnesses, and model identities."""

from fractions import Fraction as F
from itertools import product
import json
from random import Random

from quartet_gls import PAIRS, SPLITS, disagreement, fit, star_covariance


SIDE = ({0, 1}, {0, 2}, {0, 3})


def linear_solve(a, b):
    rows = [list(left) + list(right) for left, right in zip(a, b)]
    for i in range(len(a)):
        found = next(j for j in range(i, len(a)) if rows[j][i] != 0)
        rows[i], rows[found] = rows[found], rows[i]
        pivot = rows[i][i]
        rows[i] = [x / pivot for x in rows[i]]
        for j in range(len(a)):
            if i != j:
                multiplier = rows[j][i]
                rows[j] = [x - multiplier * y for x, y in zip(rows[j], rows[i])]
    return [row[len(a):] for row in rows]


def dense_fit(data, c, side, fully_nonnegative=False):
    full = [[F(i == leaf or j == leaf) for leaf in range(4)] +
            [F((i in side) != (j in side))] for i, j in PAIRS]
    best = None
    if fully_nonnegative:
        masks = list(product((0, 1), repeat=5))
    else:
        masks = [(1, 1, 1, 1, 0), (1, 1, 1, 1, 1)]
    for active in masks:
        selected = [[x for x, yes in zip(row, active) if yes] for row in full]
        combined = [row + [y] for row, y in zip(selected, data)]
        solution = linear_solve(c, combined)
        gram = [[sum(x * y for x, y in zip(col, wcol)) for wcol in zip(*solution)] for col in zip(*selected)]
        active_solution = ([] if not gram else [x[0] for x in linear_solve(
            [row[:-1] for row in gram], [[row[-1]] for row in gram])])
        it = iter(active_solution)
        params = tuple(next(it) if yes else F(0) for yes in active)
        if params[-1] < 0 or (fully_nonnegative and any(p < 0 for p in params)):
            continue
        diff = [d - sum(a * b for a, b in zip(row, params)) for d, row in zip(data, full)]
        weight_solve = [x[0] for x in linear_solve(c, [[x] for x in diff])]
        objective = sum(a * b for a, b in zip(diff, weight_solve))
        if best is None or objective < best[0]:
            best = objective, params
    return best


def random_covariance(rng):
    factor = [[F(rng.randrange(-3, 4)) for _ in PAIRS] for _ in PAIRS]
    return tuple(tuple(sum(x*y for x, y in zip(left, right)) + (i == j)
                       for j, right in enumerate(factor)) for i, left in enumerate(factor))


def nj_score_minima(data):
    def distance(i, j):
        if i == j:
            return 0
        return data[PAIRS.index((min(i, j), max(i, j)))]
    rows = [sum(distance(i, j) for j in range(4)) for i in range(4)]
    candidate = [2 * distance(0, j) - rows[0] - rows[j] for j in range(1, 4)]
    return tuple(name for name, score in zip(SPLITS, candidate) if score == min(candidate))


def assert_same_as_dense(matrix, values):
    found = fit(values, matrix)
    assert found["bionj_winners"] == nj_score_minima(values)
    for best, side in zip(found["alternatives"], SIDE):
        expected = dense_fit(values, matrix, side)
        assert (best["residual"], (*best["pendant"], best["internal"])) == expected


def verify():
    rng = Random(491277)
    general, isotropic, by_star, witnesses = 0, 0, 0, 0

    for _ in range(32):
        matrix = random_covariance(rng)
        for _ in range(5):
            values = tuple(F(rng.randrange(-8, 13), rng.randrange(1, 5)) for _ in PAIRS)
            assert_same_as_dense(matrix, values)
            general += 1
        witness = disagreement(matrix)
        assert witness is not None
        y = dict(zip(PAIRS, witness))
        for i, j in PAIRS:
            assert y[i, j] > 0
            for k in range(4):
                if k not in (i, j):
                    assert y[i, j] < y[tuple(sorted((i, k)))] + y[tuple(sorted((j, k)))]
        alternatives = fit(witness, matrix)
        assert alternatives["bionj_winners"] != alternatives["gls_winners"]
        assert all(x > 0 for a in alternatives["alternatives"] for x in a["pendant"])
        witnesses += 1

    for _ in range(12):
        edge_noise = [F(rng.randrange(1, 9)) for _ in range(4)]
        common = F(rng.randrange(1, 16), 7)
        matrix = tuple(tuple(sum(edge_noise[k] for k in set(a).intersection(b)) + common * (a == b)
                             for b in PAIRS) for a in PAIRS)
        assert disagreement(matrix) is None
        for _ in range(8):
            values = tuple(F(rng.randrange(-4, 9), 3) for _ in PAIRS)
            result = fit(values, matrix)
            assert result["same_rule_for_all_inputs"]
            assert result["bionj_winners"] == result["gls_winners"]
            isotropic += 1

    for q in product(map(F, (1, 2, 4, 8)), repeat=4):
        matrix = star_covariance(q)
        result = fit([1, 2, 1, 5, 0, 0], matrix)
        v = tuple(q[i]*q[j]+q[k]*q[l] for i,j,k,l in ((0,1,2,3),(0,2,1,3),(0,3,1,2)))
        expected = ((v[0]+v[1], v[0]), (v[0], v[0]+v[2]))
        assert result["contrast_covariance"] == expected
        assert result["same_rule_for_all_inputs"] == (max(q.count(a) for a in set(q)) >= 3)
        by_star += 1

    covariance = star_covariance(tuple(map(F, (1, 2, 4, 8))))
    values = tuple(map(F, (10, "21/2", "27/2", "27/2", "21/2", 10)))
    fixture = fit(values, covariance)
    assert fixture["bionj_winners"] == ("01|23",)
    assert fixture["gls_winners"] == ("02|13",)
    assert [a["residual"] for a in fixture["alternatives"]] == [F(1), F(49, 50), F(555, 386)]
    for side, case in zip(SIDE, fixture["alternatives"]):
        assert dense_fit(values, covariance, side, fully_nonnegative=True) == (
            case["residual"], (*case["pendant"], case["internal"]))
    return {
        "dense_gls_and_nj_comparisons": general,
        "isotropic_data_checks": isotropic,
        "star_limb_configs": by_star,
        "constructed_strict_metrics": witnesses,
        "fully_nonnegative_quartet_checks": 3,
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
