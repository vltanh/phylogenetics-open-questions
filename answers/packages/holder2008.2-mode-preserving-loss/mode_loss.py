"""Exact matrix test and worst-case margin regret. No external dependencies."""
import argparse
import json
from fractions import Fraction
from pathlib import Path


def evaluate(loss, mode, margin):
    """Ordinary report i is row i; extra rows follow all ordinary rows."""
    if not loss or not loss[0]:
        raise ValueError("empty loss matrix")
    n = len(loss[0])
    if len(loss) < n or n < 2 or any(len(row) != n for row in loss):
        raise ValueError("expected at least two truths and a rectangular loss matrix")
    if not 0 <= mode < n:
        raise ValueError("mode index outside truth set")
    g = Fraction(margin)
    if not 0 <= g <= 1:
        raise ValueError("margin must lie in [0,1]")
    L = [[Fraction(x) for x in row] for row in loss]
    baseline = [L[y][y] for y in range(n)]
    c = L[0][1] - baseline[1]
    square = c >= 0 and all(L[i][y] == baseline[y] + c*(y != i)
                             for i in range(n) for y in range(n))
    budget = all(sum(max(0, c + baseline[y]-row[y]) for y in range(n)) <= c
                 for row in L[n:])
    worst = None
    for a, row in enumerate(L):
        excess = [x-y for x, y in zip(L[mode], row, strict=True)]
        order = [mode] + sorted((j for j in range(n) if j != mode),
                                key=excess.__getitem__, reverse=True)
        total = Fraction(0)
        for k, y in enumerate(order, 1):
            total += excess[y]
            regret = g*excess[mode] + (1-g)*total/k
            if worst is None or regret > worst:
                worst = regret
                report, support = a, order[:k]
    posterior = [(1-g)/len(support) if j in support else Fraction(0) for j in range(n)]
    posterior[mode] += g
    return {"universal_mode": square and budget, "regret": str(worst), "competitor": report,
            "posterior": [str(p) for p in posterior]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text(), parse_float=Fraction)
    print(json.dumps(evaluate(data["loss"], data["mode"], data["margin"]), indent=2))
