#!/usr/bin/env python3
"""Independent exact count-law checks for the symbolic kernel calculation."""
from fractions import Fraction as Q
from evaluate import Parameters, enclose, closed_form


def direct_count_coefficients(par, max_n=35, max_s=12):
    """Sum the original iid offspring law over 1 <= N <= max_n.

    This uses the same finite convolution equations as Counts.lean and never
    uses the rational PGF kernel.  The omitted stem probability is a**max_n.
    """
    x = [par.p] + [par.b*par.q**(j-1) for j in range(1, max_s+1)]
    mass = [Q(1)] + [Q(0)]*max_s
    moment = [Q(0)]*(max_s+1)
    total = [Q(0)]*(max_s+1)
    for n in range(1, max_n+1):
        new_mass, new_moment = [], []
        for s in range(max_s+1):
            new_mass.append(sum(x[j]*mass[s-j] for j in range(s+1)))
            new_moment.append(sum(x[j]*(j*j*mass[s-j]+moment[s-j])
                                  for j in range(s+1)))
        mass, moment = new_mass, new_moment
        stem = (1-par.a)*par.a**(n-1)*(1-par.c**n)
        for s in range(1, max_s+1):
            total[s] += stem*moment[s]/(s*s)
    return total


def check(par):
    max_n, max_s = 35, 12
    direct = direct_count_coefficients(par, max_n, max_s)
    w1, C1 = par.kernel_parameters(Q(1))
    wc, Cc = par.kernel_parameters(par.c)
    U1 = Uc = Q(0)
    for s in range(1, max_s+1):
        U1 = par.q*U1+s*w1**(s-1)
        Uc = par.q*Uc+s*wc**(s-1)
        exact = (C1*(2*U1-s*w1**(s-1))-Cc*(2*Uc-s*wc**(s-1)))/(s*s)
        assert 0 <= exact-direct[s] <= par.a**max_n
    lo, hi, _ = enclose(par, 60)
    import mpmath as mp
    with mp.workdps(100):
        def m(x): return mp.mpf(x.numerator)/x.denominator
        value = closed_form(par, 100)
        # a=0 gives an exact endpoint; allow only arithmetic-rounding error here.
        rounding = mp.mpf("1e-90")
        assert m(lo)-rounding <= value <= m(hi)+rounding, (lo, value, hi)
    if par.a == 0:
        assert lo <= 1 <= hi


if __name__ == "__main__":
    cases = [
        Parameters(Q(1,2), Q(1,3), Q(1,4), Q(1,5), Q(2,5), Q(1,2)),
        Parameters(Q(0), Q(1,3), Q(1,4), Q(1,5), Q(2,5), Q(1,2)),
        Parameters(Q(1,2), Q(1,3), Q(0), Q(1,5), Q(2,5), Q(1,2)),
        Parameters(Q(1,2), Q(0), Q(1,4), Q(0), Q(0), Q(1,2)),
        Parameters(Q(2,3), Q(3,4), Q(2,3), Q(2,3), Q(1,4), Q(3,4)),
    ]
    for par in cases:
        check(par)
    print(f"Passed {len(cases)} parameter cases: direct iid count convolution,")
    print("exact kernel coefficients, certified tail intervals, and dilogarithms.")
