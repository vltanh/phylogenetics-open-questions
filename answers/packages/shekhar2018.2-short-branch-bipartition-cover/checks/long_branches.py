"""Check the Kingman rates, absorption tails and directed rounding of the cap."""

from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from bound import sample_cap


def absorption_coefficients(n):
    """Expand the convolution of independent holding times from n to one."""
    coeff = {}
    for j in range(2, n + 1):
        rate = j * (j - 1) // 2
        coeff = {i: c * Fraction(rate, rate - i) for i, c in coeff.items()}
        coeff[rate] = 1 - sum(coeff.values())
    return coeff


def check():
    with localcontext() as ctx:
        ctx.prec = 140
        for n in range(2, 32):
            coeff = absorption_coefficients(n)
            assert sum(coeff.values()) == 1
            assert coeff[1] == Fraction(3 * (n - 1), n + 1)
            for j in range(1, 15):
                t = Decimal(j) / 4
                tail = sum(Decimal(c.numerator) * (-t * i).exp() / c.denominator
                           for i, c in coeff.items())
                assert 0 < tail <= 3 * (-t).exp()
        for n in (4, 5, 10, 81, 1024):
            for delta in (Fraction(1, 20), Fraction(1, 10**50), Fraction(99999, 100000)):
                for length in (None, "0.1", "1.0986122886681097", "1.1", "3", "55"):
                    info = sample_cap(n, delta, precision=16, minimum_length=length)
                    rho = Fraction(info["clade_probability_floor"])
                    rate = Decimal(rho.numerator) / rho.denominator
                    if "exp(-f)" in info["bound"]:
                        rate = Decimal(length) - Decimal(3).ln()
                    assert rate * info["sufficient_loci"] >= (
                        Decimal((n - 3) * delta.denominator) / delta.numerator
                    ).ln()
    assert sample_cap(10)["sufficient_loci"] == 2180
    assert sample_cap(10, minimum_length=3)["sufficient_loci"] == 3
    print("Finite holding-time expansion and cap rounding passed.")


if __name__ == "__main__":
    check()
