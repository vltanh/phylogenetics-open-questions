#!/usr/bin/env python3
"""Exact Markov-category GeoPIP marginal and joint MAP for a fixed alignment.

The table API uses Fraction arithmetic. The PIP adapter is floating point and
accepts upstream pruning probabilities; it does not compute a phylogeny or MSA.
No external numerical library is required.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
import math
from pathlib import Path


def inverse(matrix):
    """Gauss-Jordan inversion. The model assumptions ensure nonsingularity."""
    m = len(matrix)
    one = matrix[0][0] * 0 + 1
    zero = one * 0
    aug = [list(row) + [one if i == j else zero for j in range(m)]
           for i, row in enumerate(matrix)]
    for j in range(m):
        candidates = [i for i in range(j, m) if aug[i][j] != 0]
        if not candidates:
            raise ValueError("Singular matrix: model assumptions are not satisfied")
        pivot = max(candidates, key=lambda i: abs(aug[i][j]))
        aug[j], aug[pivot] = aug[pivot], aug[j]
        scale = aug[j][j]
        aug[j] = [x / scale for x in aug[j]]
        for i in range(m):
            if i != j:
                scale = aug[i][j]
                aug[i] = [x - scale * y for x, y in zip(aug[i], aug[j])]
    return [row[m:] for row in aug]


def matvec(matrix, vector):
    return [sum(x * y for x, y in zip(row, vector)) for row in matrix]


def _validate(rho, alpha, transition, empty, blocks):
    m = len(alpha)
    if m == 0 or not 0 < rho <= 1:
        raise ValueError("Require at least one category and 0 < rho <= 1")
    exact = isinstance(rho, Q)
    tol = 0 if exact else 2e-12
    if not exact:
        numbers = [rho, *alpha, *empty]
        numbers += [v for row in transition for v in row]
        numbers += [v for table in blocks for row in table for v in row]
        if any(not math.isfinite(v) for v in numbers):
            raise ValueError("All numerical inputs must be finite")
    if min(alpha) < 0 or abs(sum(alpha) - 1) > tol:
        raise ValueError("Initial category probabilities must sum to one")
    if len(transition) != m or any(len(row) != m for row in transition):
        raise ValueError("Category transition matrix has the wrong dimensions")
    if any(min(row) < 0 or abs(sum(row) - 1) > tol for row in transition):
        raise ValueError("Category transition rows must be probabilities")
    if len(empty) != m or any(not 0 <= e <= 1 for e in empty):
        raise ValueError("Empty-block probabilities must lie in [0,1]")
    if len(blocks) != m or not blocks[0]:
        raise ValueError("Supply a nonempty endpoint table per category")
    size = len(blocks[0])
    for a, table in enumerate(blocks):
        if len(table) != size or any(len(row) != size for row in table):
            raise ValueError("All endpoint tables must be square and have the same size")
        for i, row in enumerate(table):
            if min(row) < 0 or any(row[j] != 0 for j in range(i)):
                raise ValueError("Block masses must be nonnegative and zero below the diagonal")
            if abs(row[i] - empty[a]) > tol:
                raise ValueError("Every diagonal entry must be its category empty mass")
            if sum(row) > 1 + tol:
                raise ValueError("Each block-prefix probability row must have mass at most one")
    return m, size - 1


def max_closure(matrix):
    """Max-product Floyd-Warshall closure, with concrete empty-step witnesses.

    Matrix entries are at most q < 1. Removing a repeated-state cycle cannot
    reduce a path's weight, so the optimum has a simple representative.
    """
    m = len(matrix)
    one = matrix[0][0] * 0 + 1
    zero = one * 0
    weight = [[one if a == b else matrix[a][b] for b in range(m)] for a in range(m)]
    first_hop = [[b if weight[a][b] > 0 else None for b in range(m)] for a in range(m)]
    for k in range(m):
        for a in range(m):
            for b in range(m):
                candidate = weight[a][k] * weight[k][b]
                if candidate > weight[a][b]:
                    weight[a][b] = candidate
                    first_hop[a][b] = first_hop[a][k]
    return weight, first_hop


def evaluate(rho, alpha, transition, empty, blocks):
    """Evaluate the normalized block-likelihood interface.

    Input blocks[a][i][j] is P_a(x[i:j]), including diagonal empty masses.
    Returns the exact marginal, an exact first count moment, and a best joint
    category-labelled raw history. MAP is over histories, not over segmentations
    after summing their category labels.
    """
    m, n = _validate(rho, alpha, transition, empty, blocks)
    zero = rho * 0
    one = zero + 1
    q = one - rho
    epsilon = [[q * empty[a] * transition[a][b] for b in range(m)] for a in range(m)]
    system = [[(one if a == b else zero) - epsilon[a][b] for b in range(m)]
              for a in range(m)]
    resolvent = inverse(system)
    max_epsilon, first_hop = max_closure(epsilon)
    suffix = [[zero] * m for _ in range(n + 1)]
    transitioned = [[zero] * m for _ in range(n + 1)]
    moment = [[zero] * m for _ in range(n + 1)]
    transitioned_moment = [[zero] * m for _ in range(n + 1)]
    best = [[zero] * m for _ in range(n + 1)]
    continued_best = [[zero] * m for _ in range(n + 1)]
    continued_category = [[0] * m for _ in range(n + 1)]
    choices = [[None] * m for _ in range(n + 1)]
    for i in range(n, -1, -1):
        rhs = [rho * blocks[a][i][n] +
               q * sum(blocks[a][i][j] * transitioned[j][a] for j in range(i + 1, n + 1))
               for a in range(m)]
        suffix[i] = matvec(resolvent, rhs)
        transitioned[i] = matvec(transition, suffix[i])
        mrhs = [suffix[i][a] +
                q * sum(blocks[a][i][j] * transitioned_moment[j][a]
                        for j in range(i + 1, n + 1)) for a in range(m)]
        moment[i] = matvec(resolvent, mrhs)
        transitioned_moment[i] = matvec(transition, moment[i])
        local_best = [rho * blocks[a][i][n] for a in range(m)]
        local_choice = [(n, None) for _ in range(m)]
        for a in range(m):
            for j in range(i + 1, n + 1):
                candidate = q * blocks[a][i][j] * continued_best[j][a]
                if candidate > local_best[a]:
                    local_best[a] = candidate
                    local_choice[a] = (j, continued_category[j][a])
        for a in range(m):
            b = max(range(m), key=lambda b: max_epsilon[a][b] * local_best[b])
            best[i][a] = max_epsilon[a][b] * local_best[b]
            choices[i][a] = (b, local_choice[b])
        for a in range(m):
            b = max(range(m), key=lambda b: transition[a][b] * best[i][b])
            continued_best[i][a] = transition[a][b] * best[i][b]
            continued_category[i][a] = b
    likelihood = sum(alpha[a] * suffix[0][a] for a in range(m))
    count_numerator = sum(alpha[a] * moment[0][a] for a in range(m))
    first = max(range(m), key=lambda a: alpha[a] * best[0][a])
    map_weight = alpha[first] * best[0][first]
    history = None
    if map_weight > 0:
        history, i, a = [], 0, first
        while True:
            exit_category, (j, following) = choices[i][a]
            current, seen = a, {a}
            while current != exit_category:
                history.append({"category": current, "start": i, "end": i})
                current = first_hop[current][exit_category]
                assert current is not None and current not in seen
                seen.add(current)
            history.append({"category": exit_category, "start": i, "end": j})
            if following is None:
                break
            i, a = j, following
    return {
        "likelihood": likelihood,
        "expected_total_blocks": count_numerator / likelihood if likelihood > 0 else None,
        "count_numerator": count_numerator,
        "map_joint_weight": map_weight,
        "map_history": history,
        "suffix": suffix,
    }


def pip_tables(categories):
    """Published PIP block formula; upstream single-column pruning is required."""
    if not categories:
        raise ValueError("At least one PIP category is required")
    n = len(categories[0]["column_probabilities"])
    blocks, empty = [], []
    for category in categories:
        nu = float(category["nu"])
        pe = float(category["empty_column_probability"])
        columns = [float(v) for v in category["column_probabilities"]]
        if not math.isfinite(nu) or not math.isfinite(pe) or nu < 0 or not 0 <= pe <= 1 or len(columns) != n:
            raise ValueError("Invalid PIP category dimensions or parameters")
        if any(not math.isfinite(p) or not 0 <= p <= 1 - pe + 1e-12 for p in columns):
            raise ValueError("Column probabilities must be compatible with the empty-column mass")
        e = math.exp(nu * (pe - 1))
        table = [[0.0] * (n + 1) for _ in range(n + 1)]
        for i in range(n + 1):
            table[i][i] = e
            log_value = nu * (pe - 1)
            for j in range(i + 1, n + 1):
                if nu == 0 or columns[j - 1] == 0:
                    log_value = -math.inf
                else:
                    log_value += math.log(nu) + math.log(columns[j - 1]) - math.log(j - i)
                table[i][j] = math.exp(log_value)
        empty.append(e)
        blocks.append(table)
    return empty, blocks


def from_json(data):
    if data.get("mode", "table") == "pip":
        empty, blocks = pip_tables(data["categories"])
        result = evaluate(float(data["rho"]), [float(x) for x in data["alpha"]],
                          [[float(x) for x in row] for row in data["transition"]], empty, blocks)
    else:
        result = evaluate(Q(str(data["rho"])), [Q(str(x)) for x in data["alpha"]],
                          [[Q(str(x)) for x in row] for row in data["transition"]],
                          [Q(str(x)) for x in data["empty"]],
                          [[[Q(str(x)) for x in row] for row in table] for table in data["blocks"]])
    if not data.get("include_suffix", False):
        result.pop("suffix")
    return result


def jsonable(value):
    if isinstance(value, Q):
        return str(value)
    if isinstance(value, list):
        return [jsonable(x) for x in value]
    if isinstance(value, dict):
        return {k: jsonable(v) for k, v in value.items()}
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(jsonable(from_json(json.loads(args.input.read_text()))), indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
