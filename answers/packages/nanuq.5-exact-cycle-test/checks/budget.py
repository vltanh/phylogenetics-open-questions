"""Compare the budgeted likelihood search with every admissible count row."""

from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cycle_test import FixedSize, greater


def moves(y, z):
    return sum(max(0, a - b) for a, b in zip(y, z))


def main():
    for n in range(1, 11):
        grid = [(i, j, n-i-j) for i in range(n+1) for j in range(n+1-i)]
        for a in (Fraction(0), Fraction(1, 6), Fraction(1, 3), Fraction(7, 8)):
            fit = FixedSize(n, a)
            ratios = {z: fit.fraction(z) for z in grid}
            for w in grid:
                last = fit.coefficients(w)
                for r in range(n+2):
                    z = fit.least_favorable(w, r)
                    assert z in ratios and moves(w, z) <= r
                    assert not any(greater(value, ratios[z]) for y, value in ratios.items()
                                   if moves(w, y) <= r)
                    controls = fit.coefficients(z)
                    assert all(x <= y for x, y in zip(last, controls, strict=True))
                    last = controls
                assert all(x == 1 for x in last)
    fit = FixedSize(20)
    level = Fraction(11, 50)
    w = (10, 9, 1)
    original = fit.calibrate(w, budget=0, alpha=level, exact=True)
    sensitive = fit.calibrate(w, budget=0, alpha=level, exact=True, errors=1)
    assert original.decision(level) == "reject" and sensitive.decision(level) == "retain"
    for r in (-1, True, 1.5):
        try:
            fit.least_favorable(w, r)
        except ValueError:
            continue
        raise AssertionError(r)
    print("Worst-case likelihood and control monotonicity agree with exhaustive rows.")


if __name__ == "__main__":
    main()
