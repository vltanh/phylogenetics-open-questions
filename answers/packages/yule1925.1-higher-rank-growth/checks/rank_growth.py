"""Certified bounds for Yule's expected number of bottom-rank taxa."""
import argparse
from fractions import Fraction as F
from math import factorial


def coefficients(rates, order):
    """Derivatives at time zero. Update one taxonomic rank at a time."""
    row = [F(1)] + [F(0)] * order
    for rate in rates:
        for k in range(1, order + 1):
            row[k] += rate * row[k-1]
    return row


def mean_bounds(rates, time, error=F(1, 10**12)):
    if not rates or any(rate <= 0 for rate in rates) or time < 0 or error <= 0:
        raise ValueError("use positive rank rates, nonnegative time and positive error")
    mass = sum(rates)*time
    k = int(mass)
    first = mass**(k+1) / factorial(k+1)
    remainder = first/(1-mass/(k+2))
    while remainder > error:
        k += 1
        first *= mass/(k+1)
        remainder = first/(1-mass/(k+2))
    h = coefficients(rates, k)
    term = F(1)
    lower = h[0]
    for i in range(1, k+1):
        term *= time/i
        lower += term*h[i]
    return lower, lower+remainder


def recover_denominator(derivatives):
    """Inverse ordinary generating series through the supplied derivative order."""
    if not derivatives or derivatives[0] != 1:
        raise ValueError("the founder mean must equal one")
    q = [F(1)]
    for n in range(1, len(derivatives)):
        q.append(-sum(derivatives[k]*q[n-k] for k in range(1, n+1)))
    return q


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("time", type=F)
    parser.add_argument("rates", nargs="+", type=F, help="per-taxon rates, from top rank to species")
    parser.add_argument("--error", type=F, default=F(1,10**12))
    args = parser.parse_args()
    lo, hi = mean_bounds(args.rates, args.time, args.error)
    print("Certified rational lower bound:", lo)
    print("Certified rational upper bound:", hi)
    print("Approximate mean:", float((lo+hi)/2))


if __name__ == "__main__":
    main()
