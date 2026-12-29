from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import exp, log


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
            assert sum(rates[k] * sum(j*j for j in js) for k, js in overlaps.items()) <= count * b2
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


if __name__ == "__main__":
    check_local_generator()
    check_moving_blocks()
    check_matching_and_determinant()
    check_geometric_and_budget()
    print("Exact generator, overlap, determinant and tilted-moment checks and clipped moving-block example passed")
