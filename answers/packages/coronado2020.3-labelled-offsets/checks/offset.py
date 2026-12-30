"""Exact dyadic-offset polynomial construction and independent count checks."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial


def digit_sum(s):
    return sum(v.bit_count() for v in range(s))


@cache
def polynomial(s):
    """Rational coefficients indexed by (slot-variable power, half-excess)."""
    if s == 0:
        return {(0, 0): Fraction(1)}
    if s == 1:
        return {(1, 0): Fraction(1)}
    rhs = Counter()
    for a in range(1, s):
        b = s - a
        shift = digit_sum(s) - digit_sum(a) - digit_sum(b) - min(a, b)
        assert shift >= 0
        for (i, u), p in polynomial(a).items():
            for (j, v), q in polynomial(b).items():
                rhs[i+j, u+v+shift] += p*q
    result = Counter()
    for (r, z), coeff in rhs.items():
        assert r >= 2
        result[r, z] += coeff / (2**r - 2)
        result[1, z] -= coeff / (2**r - 2)
    return {k:c for k,c in result.items() if c}


def spectrum(s, x):
    out = Counter()
    for (r, loss), c in polynomial(s).items():
        out[loss] += c*x**r
    assert all(p.denominator == 1 and p >= 0 for p in out.values())
    return Counter({j:int(p) for j,p in out.items() if p})


@cache
def all_plane(n):
    """All plane trees counted by (Sackin,Colless) via direct root composition."""
    if n == 1:
        return {(0, 0): 1}
    out = Counter()
    for a in range(1,n):
        for (s1,c1),p in all_plane(a).items():
            for (s2,c2),q in all_plane(n-a).items():
                out[s1+s2+n,c1+c2+abs(n-2*a)] += p*q
    return out


def slot_gain(word, width):
    if width == 1:
        return 0
    half = width//2
    a, b = word >> half, word % 2**half
    return min(a.bit_count(), b.bit_count()) + slot_gain(a,half) + slot_gain(b,half)


def test():
    for h in range(5):
        x = 2**h
        hist = Counter()
        for w in range(2**x):
            s = w.bit_count()
            hist[s,digit_sum(s)-slot_gain(w,x)] += 1
        for s in range(x+1):
            expected = Counter({z:c for (j,z),c in hist.items() if j==s})
            assert spectrum(s,x)==expected
    for n in range(1,19):
        shapes = all_plane(n)
        best_s = min(s for s,c in shapes)
        best_c = min(c for s,c in shapes)
        assert all((c-best_c)%2==0 for s,c in shapes if s==best_s)
        exact = Counter({(c-best_c)//2:v for (s,c),v in shapes.items() if s==best_s})
        x = 1<<(n.bit_length()-1)
        assert exact==spectrum(n-x,x)==spectrum(2*x-n,x)
        assert sum(shapes.values())==comb(2*n-2,n-1)//n

    minimum = [0,0]
    labelled = [0,1]
    for n in range(2,65):
        splits=[(minimum[a]+minimum[n-a]+n-2*a,a) for a in range(1,n//2+1)]
        c=min(v for v,a in splits)
        val=0
        for loss,a in splits:
            if loss==c:
                term=comb(n,a)*labelled[a]*labelled[n-a]
                val+=term//2 if 2*a==n else term
        minimum.append(c)
        labelled.append(val)
        x=1<<(n.bit_length()-1)
        s=min(n-x,2*x-n)
        assert factorial(n)*spectrum(s,x)[0] == val*2**(n-1)

    for s in range(1,17):
        p=factorial(s)*polynomial(s).get((s,0),0)
        assert 0 < p <= 1 and (p==1)==(s<=3)
        for h in range((s-1).bit_length(),18):
            x=2**h
            q=Fraction(spectrum(s,x)[0],comb(x,s))
            assert abs(p-q) <= Fraction(comb(s,2),x)
            if s==4:
                assert p==Fraction(3,7) and q==p+Fraction(4,7*(x-3))
    print('Exhaustive masks on 1,2,4,8,16 slots; full plane-tree spectra through 18 leaves;')
    print('independent labelled root counts through 64; densities and error bounds for offsets 1..16.')


if __name__ == '__main__':
    test()
