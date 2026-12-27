"""Check the sharp coupling and exposure claims with rational examples."""

from fractions import Fraction as F
from itertools import combinations, product

from discordance import (exposure_decay, exposure_interval, exposure_probabilities,
                         identified_interval, witness)


def laws(n, denominator):
    for indices in combinations(range(denominator+n-1), n-1):
        counts = tuple(y-x-1 for x, y in zip((-1, *indices), (*indices, denominator+n-1)))
        yield tuple(F(x, denominator) for x in counts)


def verify_robust():
    a = (F(2, 3), F(1, 6), F(1, 6))
    b = (F(1, 9), F(7, 9), F(1, 9))
    total = 0
    for p, r, e in product(laws(3, 5), (F(0), F(1, 5), F(1)), (F(0), F(1, 6), F(1, 3))):
        interval = identified_interval(p, a, b, r, e)
        rates = {F(j, 10) for j in range(11)}
        if interval:
            rates.update(interval)
        for g in rates:
            mandatory = tuple((1-r)*((1-g)*x+g*y) for x, y in zip(a,b))
            exact = max(sum(x-y for j, (x,y) in enumerate(zip(mandatory,p))
                            if mask & (1<<j)) for mask in range(8))
            assert (interval is not None and interval[0] <= g <= interval[1]) == (exact <= e)
            w = witness(p, a, b, r, g)
            assert tuple(sum(w[s][t][j] for s,t in product(range(3), repeat=2))
                         for j in range(3)) == p
            assert tuple(sum(sum(row) for row in origin) for origin in w) == (
                (1-r)*(1-g), (1-r)*g, r)
            assert sum(w[s][i][j] for s,i,j in product(range(3), repeat=3) if i != j) == exact
            total += 1
    return total


def verify_exposures():
    a = (F(2, 3), F(1, 6), F(1, 6))
    b = (F(1, 9), F(7, 9), F(1, 9))
    c = (F(1, 5), F(1, 2), F(3, 10))
    noise = [(F(2,3), F(1,6), F(1,6)), (F(1,5), F(3,5), F(1,5)), (F(1,4), F(1,4), F(1,2))]
    tests = 0
    for p,z in product((F(0), F(1,4), F(3,4)), (F(1,5), F(1,2), F(9,10))):
        raw = exposure_probabilities(a,b,c,p,z,6)
        obs = [tuple(sum(d*row[i] for d,row in zip(law,noise)) for i in range(3))
               for law in raw]
        assert exposure_decay(obs) == z
        first = [law[0] for law in obs[:3]]
        h = F(1, 10000)
        for perturb in product((-h, F(0), h), repeat=3):
            lo, hi = exposure_interval([x+y for x,y in zip(first,perturb)], h)
            assert lo <= z <= hi
            tests += 1
    p, z, new_z = F(1, 3), F(1, 2), F(5, 9)
    old = exposure_probabilities(a,b,c,p,z,3)
    new_p = 1-(1-p)*(1-z)/(1-new_z)
    new_c = tuple((x-(1-new_p)*y)/new_p for x,y in zip(old[0],a))
    assert min(new_c) > 0 and sum(new_c)==1
    new = exposure_probabilities(a,b,new_c,new_p,new_z,3)
    assert old[:2] == new[:2] and old[2] != new[2]
    return tests


if __name__ == '__main__':
    print(f"Verified {verify_robust()} exact one-stratum couplings and interval tests.")
    print(f"Verified {verify_exposures()} disturbed exposure intervals and the two-exposure alias.")
