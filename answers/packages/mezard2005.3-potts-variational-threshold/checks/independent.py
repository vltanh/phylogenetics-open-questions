"""Independent rational checking from transition matrices and posterior atoms."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod

from verify import ROWS, complexity_interval


def alternating_log_unit(x, evaluation_terms=36):
    """Bound log(x) on [1, 3/2] by alternating partial sums."""
    assert 1 <= x <= Q(3, 2)
    z = x-1
    lower = sum((-1)**(j+1)*z**j/j for j in range(1, evaluation_terms+1))
    return lower, lower + z**(evaluation_terms+1)/(evaluation_terms+1)


LOG_THREE_HALVES = alternating_log_unit(Q(3, 2))


def independent_log(x):
    assert x > 0
    if x < 1:
        lower, upper = independent_log(1/x)
        return -upper, -lower
    steps = 0
    while x > Q(3, 2):
        x *= Q(2, 3)
        steps += 1
    lower, upper = alternating_log_unit(x)
    return lower+steps*LOG_THREE_HALVES[0], upper+steps*LOG_THREE_HALVES[1]


def build_trial(q, p, amplitude):
    offset = (q-1)*amplitude
    first = ((1+offset)/q, *((1-amplitude)/q for _ in range(1, q)))
    second = tuple((Q(1, q)-p*x)/(1-p) for x in first)
    assert all(min(atom) > 0 and sum(atom) == 1 for atom in (first, second))
    assert all(p*x+(1-p)*y == Q(1, q) for x, y in zip(first, second))
    return ((p, first), (1-p, second))


def overlap_laws(q, k, lam, p, amplitude):
    transition = tuple(tuple(lam*(a == b)+(1-lam)/q for b in range(q)) for a in range(q))
    trial = build_trial(q, p, amplitude)
    edge, star = defaultdict(Q), defaultdict(Q)
    for (w, atom), (v, mate) in product(trial, repeat=2):
        edge[q*sum(atom[a]*transition[a][b]*mate[b] for a, b in product(range(q), repeat=2))] += w*v
    for sample in product(trial, repeat=k+1):
        overlap = q**k*sum(prod(sum(transition[a][b]*atom[b] for b in range(q))
                                for _, atom in sample) for a in range(q))
        star[overlap] += prod(weight for weight, _ in sample)
    return edge, star


def entropy_bounds(law):
    lower = upper = Q(0)
    assert sum(law.values()) == sum(x*w for x, w in law.items()) == 1
    for overlap, weight in law.items():
        left, right = independent_log(overlap)
        lower += weight*overlap*left
        upper += weight*overlap*right
    return lower, upper


def check_pair(q, k, negative, contracts, p, amplitude):
    edge, star = overlap_laws(q, k, negative, p, amplitude)
    edge_low, edge_high = entropy_bounds(edge)
    star_low, star_high = entropy_bounds(star)
    lower = (k+1)*edge_low/2-star_high
    upper = (k+1)*edge_high/2-star_low
    other_lower, other_upper = complexity_interval(q, k, negative, p, amplitude)
    assert max(lower, other_lower) <= min(upper, other_upper) < 0
    if q == 5 and k == 2:
        assert Q(-30, 10**9) < lower <= upper < Q(-28, 10**9)
    assert 0 < negative < contracts and k*contracts**2 < 1
    constant = (1-contracts)/q
    linear = contracts*(1-2*constant)-k*contracts**2
    quadratic = (k-1)*contracts**2
    assert constant*(1-constant)-linear**2/(4*quadratic) > 0


if __name__ == "__main__":
    check_pair(5, 2, Q(2, 3), Q(67, 100), Q(1, 1000), Q(199, 200))
    for q, k, negative, contracts in ROWS:
        check_pair(q, k, Q(negative, 1000), Q(contracts, 1000), Q(1, 10**6), Q(9999, 10000))
    print("Independent channel-matrix calculations certify the claimed reversals")
