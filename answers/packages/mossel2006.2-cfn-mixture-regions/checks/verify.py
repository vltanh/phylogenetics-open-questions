"""Replay exact full-cube certificates with integer and rational arithmetic."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from functools import cache
from math import lcm, prod
from pathlib import Path


SCALE = 2**64
CORNERS = tuple(product(range(2), repeat=7))
A = ((0, 1), (3, 4))
B = ((0, 4), (1, 3))
C = ((0, 3), (1, 4))
PEAK_REPS = (((0, 1), (2, 3)), ((0, 2), (1, 4)), C)


def ceildiv(n, d):
    return -(-n // d)


def log_normalized(n, d):
    """Enclose S*log(n/d) for 1 <= n/d <= 2."""
    assert d <= n <= 2*d
    rlo = SCALE * (n-d) // (n+d)
    rhi = ceildiv(SCALE * (n-d), n+d)
    lo, hi = rlo, rhi
    square_lo = rlo*rlo // SCALE
    square_hi = ceildiv(rhi*rhi, SCALE)
    lower = upper = 0
    for j in range(20):
        lower += lo // (2*j+1)
        upper += ceildiv(hi, 2*j+1)
        lo = lo*square_lo // SCALE
        hi = ceildiv(hi*square_hi, SCALE)
    # 2(1/3)^41 / (41(1-1/9)) < 1/SCALE.
    assert 18*SCALE < 8*41*3**41
    return 2*lower, 2*upper+1


LOG2LO, LOG2HI = log_normalized(2, 1)


def log_ticks(n, d):
    """Enclose S*log(n/d) for 0 < n/d <= 1."""
    assert 0 < n <= d
    k = max(0, d.bit_length() - n.bit_length())
    if n << k < d:
        k += 1
    if n << k > 2*d:
        k -= 1
    lo, hi = log_normalized(n << k, d)
    return lo-k*LOG2HI, hi-k*LOG2LO


def relative_mask(subset):
    return sum(1 << i for i in range(4) if ((i in subset) != (4 in subset)))


@cache
def supports(topology):
    masks = tuple(relative_mask((i,)) for i in range(5)) + tuple(map(relative_mask, topology))
    return tuple(tuple(e for e, mask in enumerate(masks) if (j&mask).bit_count()%2)
                 for j in range(16))


def walsh(vals):
    transformed = list(vals)
    stride = 1
    while stride < 16:
        for a in range(0, 16, 2*stride):
            for i in range(a, a+stride):
                x,y = transformed[i], transformed[i+stride]
                transformed[i], transformed[i+stride] = x+y,x-y
        stride *= 2
    return tuple(transformed)


def scaled_distributions(topology, lo, hi=None):
    """Yield all corner distributions as a vector of numerators over one denominator."""
    if hi is None:
        hi = lo
        corners = (CORNERS[0],)
    else:
        corners = CORNERS
    den = tuple(lcm(x.denominator, y.denominator) for x,y in zip(lo,hi))
    theta = tuple((d-int(2*x*d), d-int(2*y*d)) for d,x,y in zip(den,lo,hi))
    sub = supports(topology)
    unused_den = tuple(prod(den[i] for i in range(7) if i not in indices) for indices in sub)
    scale = 16*prod(den)

    def numerators():
        for corner in corners:
            t = tuple(values[side] for values,side in zip(theta,corner))
            yield walsh(tuple(d*prod(t[i] for i in idx) for d,idx in zip(unused_den,sub)))

    return scale, numerators()


def distribution(top, q):
    d, values = scaled_distributions(top, q)
    return tuple(F(n,d) for n in next(values))


def mixture(qa, qb):
    return tuple((a+b)/2 for a,b in zip(distribution(A, qa), distribution(B, qb)))


def weighted_ticks(f, qnums, qden, upper):
    return sum(a*log_ticks(n,qden)[int(upper)] for a,n in zip(f,qnums))


def score_lower(f, t, q):
    den, vals = scaled_distributions(t,q)
    return weighted_ticks(f,next(vals),den,False)/SCALE


def certify_cube(top, data, target, filename):
    """A digit 0..6 splits the named coordinate; 7 closes the box."""
    work = iter("".join(Path(__file__).with_name(filename).read_text().split()))
    count = 0
    fden = lcm(*(x.denominator for x in data))
    f = tuple(int(x*fden) for x in data)
    plow, phigh = (F(0),)*7, (F(1,2),)*7
    queue = [(plow,phigh,0)]
    while queue:
        lo,hi,depth = queue.pop()
        code = int(next(work))
        if 0 <= code < 7:
            center = (lo[code]+hi[code])/2
            queue.append((lo[:code]+(center,)+lo[code+1:],hi,depth+1))
            queue.append((lo,hi[:code]+(center,)+hi[code+1:],depth+1))
            continue
        assert code == 7
        count += 1
        den, vals = scaled_distributions(top,lo,hi)
        bounds = tuple(vals)
        max_num = tuple(max(pat) for pat in zip(*bounds))
        by_coordinate = F(weighted_ticks(f,max_num,den,True),fden*SCALE)
        if by_coordinate <= target:
            continue
        mden, mvals = scaled_distributions(top,tuple((a+b)/2 for a,b in zip(lo,hi)))
        mn = next(mvals)
        assert all(a > 0 for a in mn)
        center = F(weighted_ticks(f,mn,mden,True),fden*SCALE)
        multipliers = tuple(F(a*mden,fden*b) for a,b in zip(f,mn))
        l = lcm(*(q.denominator for q in multipliers))
        k = tuple(int(q*l) for q in multipliers)
        maximum = max(sum(a*b for a,b in zip(k,corner)) for corner in bounds)
        by_tangent = center + F(maximum,den*l) - 1
        assert by_tangent <= target, (top, depth, float(by_coordinate), float(by_tangent))
    assert next(work,None) is None
    return count


def permute_top(top, perm):
    return tuple(sorted(tuple(sorted(perm[i] for i in pair)) for pair in top))


def check_orbits():
    cherries = tuple(combinations(range(5),2))
    all_top = {(a,b) for a,b in combinations(cherries,2) if not set(a)&set(b)}
    assert len(all_top) == 15
    group = tuple(g for g in permutations(range(5)) if {permute_top(A,g),permute_top(B,g)} == {A,B})
    assert len(group)==8
    orbits = tuple({permute_top(t,g) for g in group} for t in PEAK_REPS)
    assert tuple(map(len,orbits)) == (8,4,1)
    assert set.union(*orbits) == all_top - {A,B}


def check_independent_distribution():
    cherries = tuple(combinations(range(5), 2))
    topologies = [(a,b) for a,b in combinations(cherries,2) if not set(a)&set(b)]
    q = (F(1,100),F(1,70),F(23,110),F(1,3),F(1,2),F(1,4),F(6,22))
    for t in topologies:
        # A direct probability convolution on all five bits, with reference
        # leaf projection only after the independent flips.
        masks = tuple(1 << i for i in range(5)) + tuple(sum(1<<i for i in s) for s in t)
        raw = [F(1)] + [F(0)]*31
        for mask, prob in zip(masks, q):
            raw = [(1-prob)*raw[i]+prob*raw[i^mask] for i in range(32)]
        paired = tuple(raw[i]+raw[31^i] for i in range(16))
        assert paired == distribution(t,q)
        assert sum(paired) == 1


def check_regions():
    check_orbits()
    check_independent_distribution()
    peak_q = (F(1,100),)*5 + (F(1,10),)*2
    peak_data = mixture(peak_q,peak_q)
    witness = (F(563,10000), F(563,10000), F(195,10000), F(563,10000), F(563,10000),
               F(497,10000), F(497,10000))
    for top in (A,B):
        assert score_lower(peak_data,top,witness) > F(-1264,1000)
    peak = tuple(certify_cube(t,peak_data,F(-1309,1000),f"tight-{i}.tree")
                 for i,t in enumerate(PEAK_REPS))
    qa = (F(25,1000),F(475,1000),F(49,100),F(25,1000),F(475,1000),F(5,1000),F(5,1000))
    qb = (F(475,1000),F(25,1000),F(49,100),F(475,1000),F(25,1000),F(5,1000),F(5,1000))
    excluded = mixture(qa,qb)
    outside_witness = (F(167,1000),F(167,1000),F(478,1000),F(167,1000),F(167,1000),
                       F(329,1000),F(329,1000))
    assert score_lower(excluded,C,outside_witness)>F(-2567,1000)
    outside = tuple(certify_cube(t,excluded,F(-2619,1000),f"exclusion-{i}.tree")
                    for i,t in enumerate((A,B)))
    for eps,eta,lower,upper in (
        (F(1,425),F(17,1000),F(-1264,1000),F(-1309,1000)),
        (F(1,800),F(9,1000),F(-2567,1000),F(-2619,1000)),
    ):
        assert (1-eps)**7 >= 1-eta
        assert (1+eps)**7 <= 1+eta
        assert (1+eta)*lower > (1-eta)*upper
    print(f"Exact positive and negative certificates passed, with {peak} and {outside} boxes")


if __name__ == "__main__":
    check_regions()
