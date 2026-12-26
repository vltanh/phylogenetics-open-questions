"""Finite-sample accuracy for disjoint CAMUS grafts with targeted quartet tests."""
from fractions import Fraction as F
from math import comb, isqrt


def boundary(loci, level=360):
    """Floor of sqrt(2*loci*log(level)) via the atanh series and geometric remainder."""
    def bounds(z):
        q = (F(z)-1)/(F(z)+1)
        lower = 2*sum(q**(2*j+1)/(2*j+1) for j in range(14))
        return lower, lower + 2*q**29/(29*(1-q*q))

    scale = level.bit_length()-1
    a, b = bounds(2)
    c, d = bounds(F(level,2**scale))
    lo = isqrt(int(2*loci*(scale*a+c)))
    hi = isqrt(int(2*loci*(scale*b+d)))
    assert hi == lo
    return lo


def success(loci, switches):
    """Exact marginal masses. Index 0 is the base, index 1 the alternate parent."""
    a, b, c = 40-7*switches, 5+7*switches, 5
    cutoff = boundary(loci)
    total = tested = true = default = 0
    for i in range(loci+1):
        # Fix the base count i and sum over the alternate count j.
        weight = comb(loci,i)*a**i*c**(loci-i)
        for j in range(loci-i+1):
            k = loci-i-j
            total += weight
            low = min(i,j,k)
            second = j-low > cutoff
            third = k-low > cutoff
            if second != third:
                tested += weight
                if second:
                    true += weight
            if max(j,k) > i or max(j,k) > 3*min(j,k):
                default += weight
            if k:
                weight, rem = divmod(weight*k*b, (j+1)*c)
                assert rem == 0
    assert total == 50**loci
    return tuple(F(z,total)**3 for z in (tested,true,default))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    expected = {
        (1,100): (0,21463), (1,400): (2444,1915), (1,1000): (886986,41),
        (2,100): (3537,432755), (2,400): (999018,769841), (2,1000): (1000000,957988),
    }
    for switches in (1,2):
        for n in (100,400,1000):
            values = success(n,switches)
            tested, true, default = values
            assert 0 < tested - true < F(1,10**22)
            assert (round(tested*10**6),round(default*10**6)) == expected[switches,n]
            if (switches,n) == (1,100):
                assert 2986 < tested*10**15 < 2988
            if (switches,n) == (2,1000):
                assert 395 < (1-tested)*10**19 < 396
            print(F(switches,5), n, boundary(n), *(f'{float(v):.9g}' for v in values),
                  'test error', f'{float(1-tested):.9g}')
