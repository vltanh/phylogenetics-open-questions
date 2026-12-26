#!/usr/bin/env python3
"""Check actual DP and exact solver against exhaustive retained-subset scoring."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "solver"))
from anchors import Model, endpoint_candidates, solve, conflict


def independent(model, threshold):
    n = model.n
    value, table = Fraction(0), {}
    for mask in range(1 << n):
        xs = [a for a in range(n) if mask >> a & 1]
        def follows(a, b):
            return all(sign[a] == sign[b] and sign[a] * (pos[b] - pos[a]) > 0
                       for pos, sign in zip(model.position, model.strand))
        blocks = []
        for a in xs:
            if not blocks:
                blocks.append([a])
                continue
            b = blocks[-1][-1]
            linked = follows(b, a) and all(
                not any(min(pos[a], pos[b]) < pos[x] < max(pos[a], pos[b]) for x in xs)
                for pos in model.position)
            if linked:
                blocks[-1].append(a)
            else:
                blocks.append([a])
        score = sum((model.weight[a] for a in xs), Fraction(0))
        if all(sum(model.weight[a] for a in b) >= threshold for b in blocks):
            value = max(value, score)
        if xs and all(follows(a, b) for a, b in zip(xs, xs[1:])):
            e = xs[0], xs[-1]
            table[e] = max(score, table.get(e, score))
    return value, table


def main():
    rng = Random(19412004)
    cases = dp_entries = pair_checks = 0
    for n in range(8):
        for genomes in range(1, 4):
            for trial in range(2):
                maps = [list(range(1, n + 1))]
                for _ in range(genomes - 1):
                    row = list(range(1, n + 1))
                    rng.shuffle(row)
                    maps.append([a * rng.choice((-1, 1)) for a in row])
                weights = [str(Fraction(rng.randrange(-4, 11), rng.randrange(1, 5))) for _ in range(n)]
                model = Model.from_dict({"genomes": maps, "weights": weights})
                candidates = endpoint_candidates(model)
                for threshold in (Fraction(0), Fraction(1, 3), Fraction(2), Fraction(9)):
                    opt, table = independent(model, threshold)
                    assert {(c.left, c.right): c.value for c in candidates} == table
                    dp_entries += len(table)
                    result = solve(model, threshold)
                    assert Fraction(result["objective"]) == opt, (model, threshold, result, opt)
                    assert result["objective"] == result["global_upper_bound"]
                    cases += 1
                for a, b in combinations(candidates, 2):
                    # Test the LP incidence criterion, including endpoint touching.
                    violates = any(
                        sum(lo <= p <= hi for lo, hi in (a.hull[g], b.hull[g])) > 1
                        for g in range(genomes) for p in range(n))
                    assert violates == conflict(a, b)
                    pair_checks += 1
    model = Model.from_dict({"genomes": [[-3, 1, -2], [2, -1, 3]], "weights": [2, -3, 5]})
    assert model.genomes == ((1, 2, 3), (-3, -2, -1))
    assert solve(model, Fraction(4))["objective"] == "7"
    assert solve(model, Fraction(8))["objective"] == "0"
    print(f"PASS: {cases} DP/solver comparisons; {dp_entries} endpoint-value checks; "
          f"{pair_checks} interval-clique checks; signed-reference normalization")


if __name__ == "__main__":
    main()
