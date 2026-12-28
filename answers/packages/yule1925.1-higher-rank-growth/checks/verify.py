"""Independent rational generator check and analytic special cases."""
from fractions import Fraction as F
from itertools import permutations, product
from decimal import Decimal, localcontext
from math import factorial, comb
from rank_growth import coefficients, mean_bounds, recover_denominator


def generator_derivatives(rates, n):
    state = [F(1)]*len(rates)
    values = [state[-1]]
    for _ in range(n):
        state = [sum(rate*x for rate, x in zip(rates[:i+1], state[:i+1]))
                 for i in range(len(rates))]
        values.append(state[-1])
    return values


def decimal(f):
    return Decimal(f.numerator)/Decimal(f.denominator)


def verify():
    histories = 0
    for ranks in range(1, 6):
        for rates in product((F(1,3),F(2,3),F(1)), repeat=ranks):
            derivatives = generator_derivatives(rates, 10)
            assert derivatives == coefficients(rates, 10)
            q = recover_denominator(derivatives)
            for lam in set(rates):
                assert sum(c/lam**i for i,c in enumerate(q)) == 0
            assert sum(x != 0 for x in q) == ranks+1
            assert q[ranks] == (-1)**ranks * product_all(rates)
            assert derivatives == coefficients(rates[::-1], 10)
            histories += 1
    with localcontext() as ctx:
        ctx.prec = 70
        for ranks in range(1, 7):
            for t in map(F, (0,1,3,6)):
                a=F(2,3)
                lo, hi = mean_bounds([a]*ranks,t,F(1,10**25))
                at = decimal(a*t)
                value = at.exp()*sum(Decimal(comb(ranks-1,j))*((at**j) if j else 1)
                                     /Decimal(factorial(j)) for j in range(ranks))
                assert decimal(lo) <= value <= decimal(hi)
        for rs in permutations((F(1,3),F(2,3),F(2))):
            for t in map(F,(1,2,3)):
                lo,hi=mean_bounds(rs,t,F(1,10**25))
                special=sum(decimal(x*x/product_all(x-y for y in rs if y!=x))*decimal(x*t).exp()
                            for x in rs)
                assert decimal(lo) <= special <= decimal(hi)
        rates = (F(1,2),F(1))
        enlarged = (F(1,4),*rates)
        for t in map(F, (0,1,2,3)):
            a,b=mean_bounds(rates,t),mean_bounds(rates,t+1)
            c,d=mean_bounds(enlarged,t),mean_bounds(enlarged,t+1)
            assert d[0]*a[0] > b[1]*c[1]
    print(f"{histories} exact generator and recovery checks; repeated- and distinct-rate "
          "closed forms and finite-window reinforcement checks passed.")


def product_all(values):
    result=F(1)
    for v in values:
        result*=v
    return result


if __name__ == "__main__":
    verify()
