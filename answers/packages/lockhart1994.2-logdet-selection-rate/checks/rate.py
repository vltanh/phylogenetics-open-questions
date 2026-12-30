"""Exact rational comparison of NJ traces based on positive LogDet determinants."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import exp, expm1, factorial, fsum, lcm, log, prod


def determinant(a):
    k = len(a)
    def sign(perm):
        return (-1)**sum(perm[i] > perm[j] for i, j in combinations(range(k), 2))
    return sum(sign(perm)*prod(a[i][j] for i, j in enumerate(perm))
               for perm in permutations(range(k)))


def pair_determinants(site_law, taxa, states):
    if taxa < 4 or states < 2 or not site_law or sum(site_law.values()) != 1:
        raise ValueError("supply a probability law, at least four taxa and two states")
    if any(p < 0 or len(s) != taxa or any(x not in range(states) for x in s)
           for s, p in site_law.items()):
        raise ValueError("invalid site pattern or mass")
    result = {}
    for i, j in combinations(range(taxa), 2):
        a = [[F(0) for _ in range(states)] for _ in range(states)]
        for pattern, weight in site_law.items():
            a[pattern[i]][pattern[j]] += F(weight)
        result[i, j] = determinant(a)
    return result


def linear(*terms):
    coefficients, vectors = zip(*terms)
    return tuple(sum(c*x for c, x in zip(coefficients, column))
                 for column in zip(*vectors))


def compare(a, b, det):
    """Sign of (a-b) dotted with -log(det), computed without logarithms."""
    diff = linear((1, a), (-1, b))
    scale = lcm(*(x.denominator for x in diff))
    ratio = prod(x**int(scale*c) for c, x in zip(diff, det))
    return (ratio < 1) - (ratio > 1)


def nj_certificate(pair_det, taxa, gamma=None, *, display_radius=True):
    pairs = list(combinations(range(taxa), 2))
    det = [F(pair_det[p]) for p in pairs]
    if gamma is not None and gamma <= 1:
        raise ValueError("gamma must exceed one")
    if min(det) <= 0:
        return None
    active = list(range(taxa))
    leaves = {i: frozenset([i]) for i in active}
    universe = frozenset(active)
    zero = (F(0),)*len(pairs)
    d = {p: tuple(F(h == j) for h in range(len(pairs))) for j, p in enumerate(pairs)}
    cuts, margins = set(), []
    all_guards_hold = True
    rank = taxa
    while len(active) > 3:
        n = len(active)
        def get(i, j):
            return zero if i == j else d[tuple(sorted((i, j)))]
        row = {i: linear(*[(1, get(i, j)) for j in active]) for i in active}
        choices = [(p, linear((n-2, get(*p)), (-1, row[p[0]]), (-1, row[p[1]])))
                   for p in combinations(active, 2)]
        winner, best = choices[0]
        for p, a in choices[1:]:
            if compare(a, best, det) < 0:
                winner, best = p, a
        for p, a in choices:
            c = linear((1, a), (-1, best))
            norm = sum(abs(v) for v in c)
            if norm:
                if gamma is not None:
                    den = lcm(*(v.denominator for v in c))
                    gain = prod(z**int(-den*v) for z, v in zip(det, c))
                    all_guards_hold &= gain > gamma**int(den*norm)
                if display_radius:
                    # Logs of integers avoid converting tiny rational determinants to float.
                    gap = -fsum(float(v)*(log(z.numerator)-log(z.denominator))
                                for v, z in zip(c, det))
                    margins.append(0.0 if compare(a, best, det) == 0 else gap/float(norm))
        i, j = winner
        node = leaves[i] | leaves[j]
        cuts.add(min(tuple(sorted(node)), tuple(sorted(universe-node)),
                     key=lambda s: (len(s), s)))
        remaining = [a for a in active if a not in winner]
        for a in remaining:
            d[a, rank] = linear((F(1, 2), get(i, a)),
                                (F(1, 2), get(j, a)), (F(-1, 2), get(i, j)))
        active = remaining + [rank]
        leaves[rank] = node
        rank += 1
    radius = min(margins, default=float("inf")) if display_radius else None
    return tuple(sorted(cuts)), radius, all_guards_hold


def rate_bound(min_det, radius, states, pairs, length):
    """Analytic upper bound given a population radius, with floating-point display."""
    if length < states:
        return 1.0
    threshold = factorial(states)*float(min_det)*(-expm1(-radius))
    return min(1.0, 2*pairs*exp(-(length//states)*threshold**2/2))


def certified_tree(counts, taxa, states, gamma, alpha, terms=32):
    """Return the tree only if exact rational inequalities pass at fixed alpha."""
    if not all(isinstance(v, int) and v >= 0 for v in counts.values()):
        raise ValueError("counts must be nonnegative integers")
    if not 0 < alpha < 1 or gamma <= 1 or terms < 1:
        raise ValueError("use 0 < alpha < 1, gamma > 1, and positive Taylor degree")
    alpha, gamma = F(alpha), F(gamma)
    length = sum(counts.values())
    if length < states:
        return None
    sample = {s: F(n, length) for s, n in counts.items()}
    pair_det = pair_determinants(sample, taxa, states)
    trace = nj_certificate(pair_det, taxa, gamma, display_radius=False)
    if trace is None or not trace[2]:
        return None
    falling = prod(range(length-states+1, length+1))
    signal = factorial(states)*F(length**states, falling)*min(pair_det.values())*(1-1/gamma)
    exponent = (length//states)*signal**2/2
    # Taylor sums provide an exact rational upper bound on exp(-exponent).
    series = sum(exponent**j/factorial(j) for j in range(terms+1))
    return trace[0] if 2*len(pair_det) <= alpha*series else None


def count_vectors(n, count):
    if count == 1:
        yield (n,)
        return
    for first in range(n+1):
        for rest in count_vectors(n-first, count-1):
            yield (first,)+rest


def exact_errors(site_law, taxa, states, length):
    """Exact probability and the best bad type likelihood ratio. Enumerates the support."""
    if length <= 0:
        raise ValueError("sample length must be positive")
    patterns = tuple(s for s, p in site_law.items() if p > 0)
    target = nj_certificate(pair_determinants(site_law, taxa, states), taxa, display_radius=False)
    if target is None:
        raise ValueError("population LogDet is undefined")
    total = worst = F(0)
    type_count = 0
    for c in count_vectors(length, len(patterns)):
        type_count += 1
        empirical = {s: F(k, length) for s, k in zip(patterns, c)}
        ans = nj_certificate(pair_determinants(empirical, taxa, states), taxa, display_radius=False)
        if ans is not None and ans[0] == target[0]:
            continue
        multinomial = factorial(length)//prod(factorial(k) for k in c)
        total += multinomial*prod(site_law[s]**k for s, k in zip(patterns, c))
        ratio = prod((site_law[s]/empirical[s])**k for s, k in zip(patterns, c) if k)
        worst = max(worst, ratio)
    return total, worst, type_count
