"""Exact BIONJ and covariance-aware nonnegative internal-edge quartet fits."""

import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


PAIRS = tuple(combinations(range(4), 2))
SPLITS = ("01|23", "02|13", "03|12")
PAIRED = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
RAYS = ((1, 1), (-1, 0), (0, -1))
CONTRAST = ((-1, 1, 0, 0, 1, -1), (-1, 0, 1, 1, 0, -1))


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def mv(matrix, vector):
    return tuple(dot(row, vector) for row in matrix)


def mm(a, b):
    columns = tuple(zip(*b))
    return tuple(tuple(dot(row, col) for col in columns) for row in a)


def transpose(matrix):
    return tuple(zip(*matrix))


def solve2(matrix, rhs):
    (a, b), (_, c) = matrix
    u, v = rhs
    det = a * c - b * b
    if a <= 0 or det <= 0:
        raise ValueError("the contrast covariance must be positive definite")
    return (c * u - b * v) / det, (a * v - b * u) / det


def positive_covariance(matrix):
    if len(matrix) != 6 or any(len(row) != 6 for row in matrix):
        raise ValueError("expected a 6 by 6 covariance")
    if matrix != transpose(matrix):
        raise ValueError("expected a symmetric covariance")
    lower = [[F(0)] * 6 for _ in range(6)]
    for i in range(6):
        diagonal = matrix[i][i] - sum(lower[i][j] ** 2 * lower[j][j] for j in range(i))
        if diagonal <= 0:
            raise ValueError("expected a positive definite covariance")
        lower[i][i] = diagonal
        for j in range(i + 1, 6):
            lower[j][i] = (matrix[j][i] -
                           sum(lower[i][k] * lower[j][k] * lower[k][k] for k in range(i))) / diagonal


def star_covariance(excess):
    if len(excess) != 4 or any(q <= 0 for q in excess):
        raise ValueError("expected four strictly positive pendant excesses")
    return tuple(tuple(
        sum(excess[i] for i in set(pair).intersection(other)) +
        (excess[pair[0]] * excess[pair[1]] if pair == other else 0)
        for other in PAIRS
    ) for pair in PAIRS)


def fit(distances, covariance):
    """Fit an unrestricted pendant vector and one nonnegative length per resolution."""
    y = tuple(map(F, distances))
    covariance = tuple(tuple(map(F, row)) for row in covariance)
    if len(y) != 6:
        raise ValueError("expected six distances in lexicographic pair order")
    positive_covariance(covariance)
    get = dict(zip(PAIRS, y))
    pair_sums = tuple(get[a] + get[b] for a, b in PAIRED)
    lift = mm(covariance, transpose(CONTRAST))
    contrast_cov = mm(CONTRAST, lift)
    x = mv(CONTRAST, y)
    star_residual = dot(x, solve2(contrast_cov, x))
    alternatives = []
    for name, paired, r in zip(SPLITS, PAIRED, RAYS, strict=True):
        ir = solve2(contrast_cov, r)
        value = max(0, dot(x, ir))
        norm = dot(r, ir)
        internal = value / (2 * norm)
        residual = tuple(a - 2 * internal * b for a, b in zip(x, r))
        removed = mv(lift, solve2(contrast_cov, residual))
        star_only = {edge: before - correction - (0 if edge in paired else internal)
                     for edge, before, correction in zip(PAIRS, y, removed, strict=True)}
        pendant = tuple(pendant_length(star_only, i) for i in range(4))
        improvement = value**2 / norm
        alternatives.append({"split": name, "residual": star_residual - improvement,
                             "improvement": improvement, "internal": internal,
                             "pendant": pendant})

    gamma01 = contrast_cov[0][1]
    return {
        "bionj_winners": tuple(s for s, v in zip(SPLITS, pair_sums) if v == min(pair_sums)),
        "gls_winners": tuple(a["split"] for a in alternatives
                             if a["residual"] == min(b["residual"] for b in alternatives)),
        "same_rule_for_all_inputs": contrast_cov[0][0] == contrast_cov[1][1] == 2 * gamma01,
        "pair_sums": pair_sums, "contrast_covariance": contrast_cov,
        "star_residual": star_residual, "alternatives": alternatives,
    }


def pendant_length(star_only, i):
    j, k = [u for u in range(4) if u != i][:2]
    return (star_only[tuple(sorted((i, j)))] + star_only[tuple(sorted((i, k)))] -
            star_only[tuple(sorted((j, k)))]) / 2

def disagreement(covariance):
    """Construct a strict rational disagreement for any anisotropic rational covariance."""
    probe = fit([0] * 6, covariance)
    gamma = probe["contrast_covariance"]
    if probe["same_rule_for_all_inputs"]:
        return None
    size = [dot(ray, solve2(gamma, ray)) for ray in RAYS]
    i = max(range(3), key=size.__getitem__)
    j = min(range(3), key=size.__getitem__)
    fraction = F(1, 2)
    while True:
        x = tuple(a + (1 + fraction) * b for a, b in zip(RAYS[i], RAYS[j]))
        split_sums = (F(0), *x)
        y_by_pair = {pair: value / 2 for value, paired in zip(split_sums, PAIRED)
                     for pair in paired}
        y = tuple(y_by_pair[pair] for pair in PAIRS)
        result = fit(y, covariance)
        if result["bionj_winners"] == (SPLITS[j],) and result["gls_winners"] == (SPLITS[i],):
            break
        fraction /= 2

    shift = 1 + max([0, *(-value for value in y),
                     *(-2 * limb for case in result["alternatives"] for limb in case["pendant"]),
                     *(y_by_pair[u, v] - distance(y_by_pair, u, z) - distance(y_by_pair, v, z)
                       for u, v in PAIRS for z in range(4) if z not in (u, v))])
    return tuple(value + shift for value in y)


def distance(pair_data, i, j):
    return pair_data[min(i, j), max(i, j)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    parser.add_argument("--construct", action="store_true",
                        help="construct a strict metric disagreement when the covariance allows one")
    args = parser.parse_args()
    try:
        payload = json.loads(args.problem.read_text(), parse_float=F)
        if "star_excesses" in payload:
            covariance = star_covariance(tuple(map(F, payload["star_excesses"])))
        else:
            covariance = payload["covariance"]
        if args.construct:
            witness = disagreement(covariance)
            answer = {"distances": witness, "fit": None if witness is None else fit(witness, covariance)}
        else:
            answer = fit(payload["distances"], covariance)
        print(json.dumps(answer, default=str, indent=2))
    except (KeyError, TypeError, OSError, ValueError, ZeroDivisionError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
