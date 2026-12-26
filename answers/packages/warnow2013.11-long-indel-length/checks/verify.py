from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, comb, exp, log, prod


def active_overlap(pattern, start, length):
    return sum(pattern[max(0, start):min(len(pattern), start + length)])


def event_overlaps(pattern, length):
    # Parent deletion starts can lie in the unobserved left flank.
    return [active_overlap(pattern, start, length)
            for start in range(1 - length, len(pattern))]


def check_local_generator():
    rates = {1: F(3, 10), 2: F(2, 5), 3: F(1, 7), 4: F(1, 15)}
    cap = max(rates)
    h = sum(k * rate for k, rate in rates.items())
    b2 = sum(k * k * rate for k, rate in rates.items())
    for width in range(1, 8):
        for pattern in product((0, 1), repeat=width):
            count = sum(pattern)
            overlaps = {k: event_overlaps(pattern, k) for k in rates}
            assert all(sum(jumps) == count * k for k, jumps in overlaps.items())
            truncated = sum(rates[k]*k*min(k, count) for k in rates)
            assert truncated <= b2
            assert sum(rates[k] * sum(j*j for j in js) for k, js in overlaps.items()) <= count * truncated
            for scale in (F(4, 3), F(2), F(5, 4)):
                exact = sum(rates[k] * sum(scale**j - 1 for j in js)
                            for k, js in overlaps.items())
                assert exact <= count * sum(rate * (scale**k - 1) for k, rate in rates.items())
                assert exact <= count * h / cap * (scale**cap - 1)


def clipped_choices(word, cap, nu):
    for k in range(1, cap + 1):
        for start in range(1 - k, len(word)):
            yield word[:max(0, start)] + word[min(len(word), start + k):], nu[k]


def ct_word_distribution(word, duration, cap, nu, events=48):
    uniform_rate = sum((len(word) + k - 1) * nu[k] for k in range(1, cap + 1))
    exact_step = {word: F(1)}
    z = float(uniform_rate) * duration
    poisson_weight = exp(-z)
    mixed = defaultdict(float)
    for event_count in range(events + 1):
        for state, mass in exact_step.items():
            mixed[state] += float(mass) * poisson_weight
        if event_count == events:
            break
        poisson_weight *= z / (event_count + 1)
        next_step = defaultdict(F)
        for state, mass in exact_step.items():
            choices = list(clipped_choices(state, cap, nu)) if state else []
            total = sum(rate for _, rate in choices)
            next_step[state] += mass * (1 - total / uniform_rate)
            for next_state, rate in choices:
                next_step[next_state] += mass * rate / uniform_rate
        exact_step = next_step
        assert sum(exact_step.values()) == 1
    # The Poisson-series remainder beyond events is bounded by this geometric tail.
    next_weight = poisson_weight * z / (events + 1)
    tail_bound = next_weight / (1 - z / (events + 2))
    return mixed, tail_bound


def check_moving_blocks():
    root = tuple(range(5))
    cap = 2
    nu = {1: F(1, 4), 2: F(1, 3)}
    stem, stem_tail = ct_word_distribution(root, 0.25, cap, nu)
    pair_count = defaultdict(float)
    error = stem_tail
    for ancestral, weight in stem.items():
        if not ancestral:
            pair_count[0] += weight
            continue
        first, first_tail = ct_word_distribution(ancestral, 0.50, cap, nu)
        second, second_tail = ct_word_distribution(ancestral, 0.75, cap, nu)
        error += weight * (first_tail + second_tail)
        for a, wa in first.items():
            for b, wb in second.items():
                pair_count[len(set(a) & set(b))] += weight * wa * wb
    h = sum(k * rate for k, rate in nu.items())
    p = exp(-float(h) * (0.25 + 0.50 + 0.75))
    assert abs(sum(pair_count.values()) - 1) <= error + 1e-12
    for theta in (0.15, 0.5, 1.5):
        moment = sum(weight * exp(-theta * count / cap) for count, weight in pair_count.items())
        bound = (1 - p + p * exp(-theta)) ** (len(root) / cap)
        assert moment + error <= bound + 1e-12


def check_matching_and_determinant():
    universe = range(4)
    subsets = [set(s) for n in range(1, 5) for s in combinations(universe, n)]
    for a, b in product(subsets, repeat=2):
        overlap_loss = 1 - F(len(a & b), max(len(a), len(b)))
        for symbol_pattern in product((0, 1), repeat=4):
            fa = F(sum(symbol_pattern[i] for i in a), len(a))
            fb = F(sum(symbol_pattern[i] for i in b), len(b))
            assert abs(fa - fb) <= overlap_loss
    tables = [tuple(F(x, 4) for x in entries) for entries in product(range(5), repeat=4)
              if sum(entries) == 4]

    def determinant(table):
        a, b, c, d = table
        return a*d - b*c

    for a, b in product(tables, repeat=2):
        assert abs(determinant(a) - determinant(b)) <= sum(abs(x - y) for x, y in zip(a, b))


def check_geometric_and_budget():
    r, g = F(3, 5), F(6, 5)
    partial = sum(k*k*g**k*(1-r)**2*r**(k-1) for k in range(1, 301))
    exact = (1-r)**2*g*(1+r*g)/(1-r*g)**3
    assert 0 < exact - partial < F(1, 10**25)
    p, w, rho, n, q, delta = 0.2, 0.1, 0.02, 10, 4, 0.05
    m = n * (n-1) // 2
    u = rho * (1 - exp(-w/4)) / q**2
    c = 1 / 32
    root_len = max(log(2*m/delta)/c, log(4*m*q*q/delta)/(u*u)) / p
    assert m * exp(-root_len*p*c) + 2*m*q*q*exp(-root_len*p*u*u) <= delta


def determinant(cells, q):
    def signed_term(p):
        inversions = sum(x > y for x, y in combinations(p, 2))
        return (-1)**inversions * prod(cells[i*q+j] for i, j in enumerate(p))
    return sum(signed_term(p) for p in permutations(range(q)))


def matching_counts(x, y, candidate, q):
    counts = [0]*(q*q)
    for i, j in candidate:
        counts[q*x[i]+y[j]] += 1
    return tuple(counts)


def all_matchings(n, m, t):
    for a in combinations(range(n), t):
        for b in combinations(range(m), t):
            yield tuple(zip(a, b))


def prefix_counts(x, y, t, q):
    empty = (0,)*(q*q)
    previous = [{empty} for _ in range(len(y)+1)]
    for a in x:
        current = [{empty}]
        for j, b in enumerate(y):
            totals = current[-1] | previous[j+1]
            for table in previous[j]:
                if sum(table) < t:
                    w = list(table)
                    w[q*a+b] += 1
                    totals.add(tuple(w))
            current.append(totals)
        previous = current
    return {table for table in previous[-1] if sum(table) == t}


def check_search():
    words = [w for size in range(5) for w in product(range(2), repeat=size)]
    for x, y in product(words, repeat=2):
        for t in range(min(len(x), len(y))+1):
            direct = {matching_counts(x, y, c, 2) for c in all_matchings(len(x), len(y), t)}
            assert prefix_counts(x, y, t, 2) == direct

    # Each label independently carries a pair drawn from Q.
    # Unobserved ends are integrated out in this finite enumeration.
    left, right = (0,1,3,4), (1,2,3,4)
    T = 3
    candidates = list(all_matchings(len(left), len(right), T))
    masses = (3,1,1,3)
    Q = tuple(F(k, sum(masses)) for k in masses)
    accumulated = {c: [0]*4 for c in candidates}
    for assignment in product(range(4), repeat=5):
        mass = prod(masses[w] for w in assignment)
        x = [assignment[k]//2 for k in left]
        y = [assignment[k]%2 for k in right]
        for c in candidates:
            table = matching_counts(x, y, c, 2)
            for j in range(4):
                accumulated[c][j] += mass*table[j]

    for c in candidates:
        r = F(sum(left[i] == right[j] for i, j in c), T)
        actual = tuple(F(n, T*sum(masses)**5) for n in accumulated[c])
        assert actual == tuple(r*p+(1-r)/4 for p in Q)
        assert determinant(actual, 2) == r*determinant(Q, 2)

    for q in (2,3,4):
        entries = [q*q*(i == j)+i+j+1 for i, j in product(range(q), repeat=2)]
        Q = tuple(F(x, sum(entries)) for x in entries)
        pi = [sum(Q[i*q:i*q+q]) for i in range(q)]
        assert determinant(Q, q) > 0
        for r in (F(0), F(1,4), F(2,3), F(1)):
            mixed = [r*Q[q*i+j]+(1-r)*pi[i]*pi[j] for i, j in product(range(q), repeat=2)]
            assert determinant(mixed, q) == r**(q-1)*determinant(Q, q)


def check_coloring():
    for n, m in product(range(1,6), repeat=2):
        for k in range(1, min(n,m)+1):
            for truth in all_matchings(n,m,k):
                for t in range(1,k+1):
                    for c in all_matchings(n,m,t):
                        colors = []
                        for i, (a,b) in enumerate(c):
                            previous = [j for j, (u,v) in enumerate(c[:i])
                                        if (u,b) in truth or (a,v) in truth]
                            assert len(previous) <= 1
                            colors.append(1-colors[previous[0]] if previous else 0)
                        for i, j in combinations(range(t), 2):
                            if colors[i] == colors[j]:
                                assert (c[i][0], c[j][1]) not in truth
                                assert (c[j][0], c[i][1]) not in truth


def check_budgets():
    # nu[k] = 1/(k^2*(k+1)) has unit first hazard and infinite second moment.
    # The tail beyond L contributes L/(L+1) to the truncated second moment.
    for L in (1,2,8,32,128):
        truncated = sum(F(1,k+1) for k in range(1,L+1)) + F(L,L+1)
        assert truncated == sum(F(1,k) for k in range(1,L+1))
        assert float(truncated/L) <= (1+log(L))/L + 1e-15
        sigma, b1 = F(1,4), F(1,16)
        gap_bound = (1+sigma)*L + 1
        margin = sigma*L - gap_bound*b1
        assert margin > 0
        squared_partial = sum(F(min(k,L)**2,k*k*(k+1)) for k in range(1,2*L+1))
        tail_bound = F(L*L,2*L+1) / (2*L+1)
        assert squared_partial + tail_bound <= truncated
        assert gap_bound*b1*squared_partial/margin**2 <= gap_bound*b1*truncated/margin**2
        for jumps in product((1,2,L,L+1), repeat=3):
            if sum(jumps) > sigma*L:
                assert sum(min(j,L) for j in jumps) >= sigma*L

    for kappa in (F(1,20), F(1,4), F(3,5)):
        for L in range(1,80):
            lo = ceil((1-kappa/4)*L)
            hi = int((1+kappa/4)*L)
            for j in range(lo, hi+1):
                t = ceil((1-kappa/2)*j)
                assert 1 <= t <= lo
                assert (1-kappa)*L <= t
                assert log(comb(hi,t)) <= 2*kappa*L*log(exp(1)*(1+kappa)/(2*kappa))

    n, q, w, rho, delta = 4, 2, 1., .04, .05
    kappa, hazard, b, s = 1e-8, 1e-9, 1e-10, 1.
    p, epsilon = exp(-hazard), kappa/8
    assert (1-epsilon)*p >= 1-kappa/4
    m = comb(n,2)
    u = rho*(1-exp(-w/4))/q**2
    cD = p*epsilon**2/(2*2)
    cI = s*kappa/4-(1+kappa/4)*b
    cS = (1-kappa)*u**2-4*kappa*log(exp(1)*(1+kappa)/(2*kappa))
    assert min(cD,cI,cS)>0
    L = ceil(max(log(3*m/delta)/cD, log(3*n*exp(b)/delta)/cI, log(6*m*q*q/delta)/cS))
    assert m*exp(-L*cD)+n*exp(b-L*cI)+2*m*q*q*exp(-L*cS) <= delta


if __name__ == "__main__":
    check_local_generator()
    check_moving_blocks()
    check_matching_and_determinant()
    check_geometric_and_budget()
    check_search()
    check_coloring()
    check_budgets()
    print("Generator, tail, matching, determinant, concentration inputs and length checks passed")
