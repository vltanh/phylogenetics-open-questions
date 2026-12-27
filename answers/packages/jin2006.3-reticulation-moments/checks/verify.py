"""Exact synthetic checks using likelihood kernels on finite abstract alphabets."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

from integrate import Factor, bernoulli_factor, beta_switch_moment, eliminate


def switching_expansion(factors, beta):
    """Independent reference without quadrature or bucket elimination."""
    total = Q(0)
    for assignments in product(*(factor.table for factor in factors)):
        ones, zeros = Counter(), Counter()
        for factor, bits in zip(factors, assignments, strict=True):
            for var, bit in zip(factor.scope, bits, strict=True):
                (ones if bit else zeros)[var] += 1
        total += prod(factor.table[bits] for factor, bits in zip(factors, assignments, strict=True)) * prod(
            beta_switch_moment(*shape, ones[var], zeros[var]) for var, shape in beta.items()
        )
    return total


def check_integration():
    degrees = range(4)
    rule = {Q(1, 3): Q(1, 2), Q(2, 3): Q(1, 2)}
    for i in degrees:
        for j in range(4-i):
            assert sum(w * x**i * (1-x)**j for x, w in rule.items()) == beta_switch_moment(4, 4, i, j)
    rng = Random(6135)
    for n in range(2, 8):
        scopes = [(i, i+1) for i in range(n-1)] + [(i,) for i in range(n)]
        factors = [
            Factor(scope, {bits: Q(rng.randint(1, 99), 100) for bits in product((0, 1), repeat=len(scope))})
            for scope in scopes
        ]
        beta = dict.fromkeys(range(n), (4, 4))
        local_rules = {i: rule for i in range(n)}
        exact, width = eliminate(factors, local_rules, range(n))
        assert width == 2
        assert exact == switching_expansion(factors, beta)
        if n <= 6:
            assert eliminate(factors, local_rules, reversed(range(n))) == (exact, width)
        if n <= 4:
            brute = Q(0)
            for nodes in product(rule, repeat=n):
                point = dict(enumerate(nodes))
                brute += prod(rule[x] for x in nodes) * prod(bernoulli_factor(f.scope, f.table, point) for f in factors)
            assert exact == brute


def check_two_site_gap():
    p0 = (Q(3, 4), Q(1, 4))
    p1 = (Q(1, 4), Q(3, 4))
    joint = {}
    fixed = {}
    for a, b in product(range(2), repeat=2):
        factors = [Factor((0,), {(0,): p0[i], (1,): p1[i]}) for i in (a, b)]
        joint[a,b], _ = eliminate(factors, {0: {Q(1, 3): Q(1, 2), Q(2, 3): Q(1, 2)}}, [0])
        fixed[a,b], _ = eliminate(factors, {0: {Q(1, 2): Q(1)}}, [0])
        assert joint[a,b]-fixed[a,b] == Q(1, 36)*(p1[a]-p0[a])*(p1[b]-p0[b])
    assert sum(joint.values()) == sum(fixed.values()) == 1
    assert sum(abs(joint[key]-fixed[key]) for key in joint)/2 == Q(1, 72)



def check_correlated_recovery():
    scopes = ((0, 1), (1, 2), (0, 2))
    law = ((Q(1, 3), (Q(1, 7), Q(2, 7), Q(5, 7))),
           (Q(2, 3), (Q(5, 6), Q(4, 6), Q(1, 6))))
    outcomes = tuple(product((0, 1), repeat=2))
    kernels = {
        x: {sw: prod(Q(3, 4) if a == b else Q(1, 4) for a, b in zip(x, sw, strict=True))
            for sw in outcomes}
        for x in outcomes
    }
    joint = {
        x: sum(weight * prod(bernoulli_factor(scope, kernels[outcome], point)
                            for scope, outcome in zip(scopes, x, strict=True))
               for weight, point in law)
        for x in product(outcomes, repeat=3)
    }
    assert sum(joint.values()) == 1
    incident = tuple(tuple(i for i, scope in enumerate(scopes) if r in scope) for r in range(3))
    for degree in product(range(3), repeat=3):
        used = tuple(
            (i, scopes[i].index(r))
            for r, count in enumerate(degree)
            for i in incident[r][:count]
        )
        recovered = sum(px * prod(2*x[i][j] - Q(1, 2) for i, j in used) for x, px in joint.items())
        exact = sum(w * prod(x**a for x, a in zip(node, degree, strict=True)) for w, node in law)
        assert recovered == exact


def check_boundaries():
    assert eliminate([], {}, []) == (1, 0)
    assert eliminate([Factor((), {(): Q(2, 3)})], {0: {Q(0): 1}}, [0]) == (Q(2, 3), 0)
    for bad in (Factor((0, 0), {}), Factor((1,), {}), Factor((0,), {(1,): 1})):
        try:
            eliminate([bad], {0: {Q(0): 1}}, [0])
        except ValueError:
            continue
        raise AssertionError("invalid factor")
    # Full grid versus a finite singular marginal mixed with a continuous marginal.
    scope = (0, 1)
    joint = Factor(scope, {bits: Q(1+bits[0]+2*bits[1], 5) for bits in product((0, 1), repeat=2)})
    local = Factor((0,), {(0,): Q(1, 4), (1,): Q(3, 5)})
    factors = [joint]*3 + [local]*4
    fixed = {Q(1, 5): Q(1, 4), Q(3, 5): Q(3, 4)}
    beta = {Q(1, 3): Q(1, 2), Q(2, 3): Q(1, 2)}
    direct = Q(0)
    for a, w in fixed.items():
        for bits in product((0, 1), repeat=3):
            direct += (w * bernoulli_factor((0,), local.table, {0: a})**4 *
                       prod((1-a)*joint.table[0, b]+a*joint.table[1, b] for b in bits) *
                       beta_switch_moment(4, 4, sum(bits), 3-sum(bits)))
    for order in ((0, 1), (1, 0)):
        assert eliminate(factors, {0: fixed, 1: beta}, order) == (direct, 2)


def check_best_score():
    values = {bits: Q(1 + 2*bits[0] + 3*bits[1], 7) for bits in product((0, 1), repeat=2)}
    means = (Q(1, 4), Q(2, 3))

    def best(point):
        return max(v * prod(x if bit else 1-x for x, bit in zip(point, bits, strict=True))
                   for bits, v in values.items())

    def integrated(rules):
        return sum(best(z) * rules[0][z[0]] * rules[1][z[1]] for z in product(*rules))

    fixed = [{x: Q(1)} for x in means]
    extreme = [{Q(0): 1-x, Q(1): x} for x in means]
    middle = [{x/2: 1-x, (1+x)/2: x} for x in means]
    assert integrated(fixed) == best(means)
    assert integrated(extreme) == bernoulli_factor((0, 1), values, means)
    assert integrated(fixed) < integrated(middle) < integrated(extreme)


if __name__ == "__main__":
    check_integration()
    check_two_site_gap()
    check_correlated_recovery()
    check_boundaries()
    check_best_score()
    print("Moment inversion, local integration, variation and best-score bounds verified.")
