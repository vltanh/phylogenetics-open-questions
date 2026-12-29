"""Certified local ranks for finite-time reversible DNA log-odds scores.

Only Python integers and fractions are used. Nucleotide order A,C,G,T.
Each six-digit code ties the rates on AC,AG,AT,CG,CT,GT (IQ-TREE notation).
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from functools import lru_cache
import argparse
from math import factorial, lcm

EDGES = list(combinations(range(4), 2))
ENTRIES = [(a, b) for a in range(4) for b in range(a, 4)]
MODELS = [
    ("JC69", "000000", "eq"), ("F81", "000000", "free"),
    ("K80", "010010", "eq"), ("T92", "010010", "gc"),
    ("HKY85", "010010", "free"), ("F84", "F84", "free"),
    ("TNe", "010020", "eq"), ("TN93", "010020", "free"),
    ("K81", "012210", "eq"), ("K81u", "012210", "free"),
    ("TPM2", "010212", "eq"), ("TPM2u", "010212", "free"),
    ("TPM3", "012012", "eq"), ("TPM3u", "012012", "free"),
    ("TIMe", "012230", "eq"), ("TIM", "012230", "free"),
    ("TIM2e", "010232", "eq"), ("TIM2", "010232", "free"),
    ("TIM3e", "012032", "eq"), ("TIM3", "012032", "free"),
    ("TVMe", "012314", "eq"), ("TVM", "012314", "free"),
    ("SYM", "012345", "eq"), ("GTR", "012345", "free"),
]

# A closed interval [a/SCALE,b/SCALE], rounded outwards after each operation.
SCALE = 1 << 185


def interval(x, y=None):
    x, y = F(x) * SCALE, F(x if y is None else y) * SCALE
    return (x.numerator // x.denominator, -((-y.numerator) // y.denominator))


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def minus(x, y):
    return x[0]-y[1], x[1]-y[0]


def times(x, y):
    vals = [a*b for a in x for b in y]
    return min(vals)//SCALE, -((-max(vals))//SCALE)


def over(x, y):
    if y[0] <= 0 <= y[1]:
        raise ZeroDivisionError("uncertified divisor")
    lower = min((a*SCALE)//b for a in x for b in y)
    upper = max(-((-a*SCALE)//b) for a in x for b in y)
    return lower, upper


def log_reduced(y):
    # log(y) = 2 atanh((y-1)/(y+1)), for an exact rational 1 <= y <= 2.
    assert 1 <= y <= 2
    z = interval((y-1)/(y+1))
    z2, term, total = times(z,z), z, (0,0)
    for i in range(70):
        total = plus(total, over(term, interval(2*i+1)))
        term = times(term, z2)
    # The omitted nonnegative tail is <= 2*z^141/((141)*(1-z^2)) < 1/SCALE.
    return 2*total[0], 2*total[1]+1


LOG2 = log_reduced(F(2))


def log_point(x):
    assert x > 0
    k = x.numerator.bit_length()-x.denominator.bit_length()
    y = x / F(2)**k
    if y < 1:
        k -= 1
        y *= 2
    return plus(log_reduced(y), times(interval(k), LOG2))


def logarithm(x):
    return log_point(F(x[0], SCALE))[0], log_point(F(x[1], SCALE))[1]


def product_matrix(a, b):
    bt = list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in bt] for row in a]


def exponential(a):
    # Taylor polynomial exactly over a common integer denominator.
    n = len(a)
    identity = [[int(i == j) for j in range(n)] for i in range(n)]
    den = lcm(*(F(x).denominator for row in a for x in row))
    m = [[int(x*den) for x in row] for row in a]
    norm = F(max(sum(abs(x) for x in row) for row in m), den)
    order = 88
    assert norm < F(order+2, 2)
    error = 2*norm**(order+1)/factorial(order+1)
    power, total, divisor = identity, identity, 1
    for k in range(1, order+1):
        power = product_matrix(power, m)
        step = k*den
        total = [[step*x+y for x,y in zip(r,s)] for r,s in zip(total,power)]
        divisor *= step
    return [[interval(F(x,divisor)-error, F(x,divisor)+error) for x in row] for row in total]


def parameters(code, freq):
    if freq == "eq":
        pi, dirs = [F(1,4)]*4, []
    elif freq == "gc":
        pi, dirs = [F(k,10) for k in (1,4,4,1)], [[1,-1,-1,1]]
    else:
        pi = [F(k,20) for k in (2,4,5,9)]
        dirs = [[int(i==j)-int(i==3) for i in range(4)] for j in range(3)]
    nr = 2 if code == "F84" else len(set(code))
    rates = [F(k,10) for k in (3,8,5,12,9,15)[:nr]]
    def build(dp, dr, derivative):
        a = [[F(0) for _ in range(4)] for _ in range(4)]
        for pos,(i,j) in enumerate(EDGES):
            if code == "F84":
                u, du = rates[0], dr[0]
                if (i,j) in ((0,2),(1,3)):
                    group = pi[i]+pi[j]
                    u += rates[1]/group
                    du += dr[1]/group-rates[1]*(dp[i]+dp[j])/group**2
            else:
                k = int(code[pos])
                u, du = rates[k], dr[k]
            for l,h in ((i,j),(j,i)):
                a[l][h] = du*pi[h]+u*dp[h] if derivative else u*pi[h]
        for i in range(4):
            a[i][i] = -sum(a[i])
        return a
    zero = [0]*4
    q = build(zero, [0]*nr, False)
    directions = [(dp, build(dp,[0]*nr,True)) for dp in dirs]
    for j in range(nr):
        directions.append((zero, build(zero,[int(i==j) for i in range(nr)],True)))
    return pi, q, directions


def rank_lower(matrix):
    # Complete pivoting. A counted pivot has an enclosure excluding zero.
    a = [list(row) for row in matrix]
    for k in range(min(len(a), len(a[0]))):
        candidates = [(min(abs(lo),abs(hi)), i, j)
                      for i in range(k,len(a)) for j in range(k,len(a[0]))
                      for lo,hi in [a[i][j]] if lo*hi > 0]
        if not candidates:
            return k
        _, i, j = max(candidates)
        a[k], a[i] = a[i], a[k]
        for row in a:
            row[k],row[j] = row[j],row[k]
        for i in range(k+1,len(a)):
            ratio = over(a[i][k],a[k][k])
            for j in range(k+1,len(a[0])):
                a[i][j] = minus(a[i][j],times(ratio,a[k][j]))
    return min(len(a),len(a[0]))


def lower(code, freq):
    pi, q, directions = parameters(code, freq)
    p = exponential(q)
    rows = [[interval(1), logarithm(over(p[i][j],interval(pi[j])))] for i,j in ENTRIES]
    for dp, dq in directions:
        block = [q[i]+dq[i] for i in range(4)] + [[0]*4+q[i] for i in range(4)]
        expblock = exponential(block)
        for row,(i,j) in zip(rows,ENTRIES):
            row.append(minus(over(expblock[i][4+j], p[i][j]), interval(F(dp[j],pi[j]))))
    return rank_lower(rows)+1


# Sparse integer polynomials as dictionaries of sorted tuples of variable IDs.
def pmul(a,b):
    out = {}
    for x,c in a.items():
        for y,d in b.items():
            z = tuple(sorted(x+y))
            out[z] = out.get(z,0)+c*d
    return {z:c for z,c in out.items() if c}


def psum(terms):
    out = {}
    for t in terms:
        for z,c in t.items():
            out[z] = out.get(z,0)+c
    return {z:c for z,c in out.items() if c}


def upper(code, freq):
    # F84 is contained in TN93 on the positive-exchangeability domain.
    if code == "F84":
        code = "010020"
    pi = [{} for _ in range(4)]
    for i in range(4):
        pi[i] = {():1} if freq=="eq" else {((6+int(i in (1,2)) if freq=="gc" else 6+i),):1}
    a = [[{} for _ in range(4)] for _ in range(4)]
    for k,(i,j) in enumerate(EDGES):
        r = {(int(code[k]),):1}
        a[i][j],a[j][i] = pmul(r,pi[j]),pmul(r,pi[i])
    for i in range(4):
        a[i][i] = {z:-c for z,c in psum(a[i]).items()}
    powers = [[[{():1} if i==j else {} for j in range(4)] for i in range(4)]]
    for _ in range(3):
        powers.append([[psum(pmul(powers[-1][i][k], a[k][j]) for k in range(4))
                        for j in range(4)] for i in range(4)])
    reps = []
    for i,j in ENTRIES:
        if not any(all(pmul(m[i][j],pi[l]) == pmul(m[k][l],pi[j]) for m in powers)
                   for k,l in reps):
            reps.append((i,j))
    return len(reps)+1


def rate_partitions(code="0"):
    """Restricted-growth strings enumerate the set partitions of six rates."""
    if len(code) == 6:
        yield code
        return
    for label in range(int(max(code)) + 2):
        yield from rate_partitions(code + str(label))


def orbit_representative(code):
    def relabel(order):
        labels = {}
        result = []
        for i, j in EDGES:
            edge = tuple(sorted((order[i], order[j])))
            old = code[EDGES.index(edge)]
            result.append(labels.setdefault(old, str(len(labels))))
        return "".join(result)
    return min(relabel(order) for order in permutations(range(4)))


@lru_cache(maxsize=None)
def bounds(code, freq):
    lo, hi = lower(code, freq), upper(code, freq)
    assert 2 <= lo <= hi <= 11
    return lo, hi


def catalogue():
    codes = list(rate_partitions())
    assert len(codes) == len(set(codes)) == 203
    print("rate_code\tfrequencies\trepresentative\tlower_d\tupper_d")
    for code in codes:
        representative = orbit_representative(code)
        for freq in ("eq", "free"):
            lo, hi = bounds(representative, freq)
            print(code, freq, representative, lo, hi, sep="\t")


def intron_example():
    """Certify the gap statistics of all optima under the unrounded log-odds."""
    from verify_matrix import DNA, FLY, best_summaries

    pi = [F(3,10), F(1,5), F(3,20), F(7,20)]
    scale = 10**8
    bias = 100
    assert min(map(len, FLY)) < bias
    for ct, expected in ((F(4,5), (29,7)), (F(2), (15,5))):
        q = [[F(0)]*4 for _ in range(4)]
        for i, j in EDGES:
            exchange = {"AG": F(4,5), "CT": ct}.get(DNA[i]+DNA[j], F(3,10))
            q[i][j], q[j][i] = exchange*pi[j], exchange*pi[i]
        for i in range(4):
            q[i][i] = -sum(q[i])
        transition = exponential(q)
        scores = {}
        for i, j in ENTRIES:
            lo, hi = logarithm(over(transition[i][j], interval(pi[j])))
            v = lo*scale // SCALE
            assert hi*scale < (v+1)*SCALE
            scores[DNA[i], DNA[j]] = scores[DNA[j], DNA[i]] = v

        # A competitor differing in either count gains at least 'bias' units
        # relative to the expected counts under one of the four perturbations.
        # A rounded optimum with the expected counts still wins that comparison.
        # Rounding down every diagonal loses strictly fewer than 'bias' units.
        for de, dg in ((0,0), (bias,0), (-bias,0), (0,bias), (0,-bias)):
            best = best_summaries(*FLY, scores, scale//4+de, 2*scale+dg)
            assert {(spaces,runs) for _,spaces,runs in best} == {expected}
        print(f"Fly introns, CT exchangeability {ct}: {expected[0]} gap positions, {expected[1]} runs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="write the 406-row TSV catalogue")
    if parser.parse_args().all:
        catalogue()
    else:
        expected = [(3,3),(6,6),(4,4),(5,5),(8,8),(8,8),(6,6),(8,8),
                    (5,5),(9,11),(6,8),(9,9),(6,8),(9,9),(7,7),(10,11),
                    (7,8),(9,9),(7,8),(9,9),(8,11),(11,11),(9,11),(11,11)]
        for (name, code, freq), claim in zip(MODELS, expected, strict=True):
            lo, hi = bounds(code, freq)
            assert (lo, hi) == claim, (name, lo, hi)
            print(f"{name:8} {lo:2} {hi:2}")
        intron_example()
