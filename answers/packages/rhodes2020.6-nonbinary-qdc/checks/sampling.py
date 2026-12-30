"""Exact cutoff ties, named taxa, bounded bias and calibration checks."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "algorithm"))
from qdc import call_set, confidence_radius, infer_from_counts


def rejects(*args, **kwargs):
    try:
        infer_from_counts(*args, **kwargs)
    except ValueError:
        return
    raise AssertionError("invalid input accepted")


def main():
    with localcontext() as ctx:
        ctx.prec = 85
        for n in [1, 2, 113, 10**6, 10**30]:
            for q in [1, 32, 3**12]:
                for delta in [F(3, 4), F(1, 20), F(1, 2**53), F(1, 10**90)]:
                    got = confidence_radius(n, q, delta)
                    true = ((Decimal(3*q*delta.denominator) /
                             Decimal(delta.numerator)).ln() / (2*n)).sqrt()
                    val = Decimal(got.numerator) / Decimal(got.denominator)
                    assert true <= val <= true * (1 + Decimal("1e-17"))
    taxa = ("A", "B", "C", "D")
    counts = {taxa: (400, 300, 300)}
    assert infer_from_counts(taxa, counts)["splits"] == (("C", "D"),)
    biased = infer_from_counts(taxa, counts, bias={taxa: F(1, 20)})
    assert biased["splits"] == ()
    assert set(biased["tree"]) - set(taxa) == {-1}
    leaves = ("apple", "beech", "cedar", "elm", "gum", "pine")
    stars = {q: (10, 10, 10) for q in combinations(leaves, 4)}
    assert not infer_from_counts(leaves, stars)["splits"]
    assert call_set([F(1, 2), F(1, 4), F(1, 4)], F(1, 6)) == set()
    assert call_set([F(1, 2), F(1, 4), F(1, 4)], F(1, 6)-F(1, 10**35)) == {0}
    rejects(taxa, counts, bias={})
    rejects(taxa, counts, bias={taxa: -1})
    rejects(taxa, {taxa: (0, 0, 0)})
    rejects(taxa, {taxa: (500, 500, 0)})
    rejects(taxa + ("D",), counts)
    rejects(taxa, {})
    print("Radii, ties, text labels, bias bounds, conflicts and missing data passed.")


if __name__ == "__main__":
    main()
