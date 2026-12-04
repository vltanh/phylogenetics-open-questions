"""Compare signed tree likelihoods with direct positive offspring convolutions."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod

from fragment_likelihood import coefficients, emissions, likelihood

ROOT_CONTINUE = Q(1, 2)


def edge(z):
    """TKF91 with lambda=1, mu=2, z=exp(-t). Includes t=0 by the identity."""
    b = (1 - z) / (2 - z)
    e = 2 * b
    survives = z**2
    return b, e, survives * (1 - b), (1 - survives - e) * (1 - b)


def arithmetic(parents, trace, profiles):
    branches = [(ROOT_CONTINUE, Q(0), Q(0), Q(0))]
    branches.extend(edge(z) for z in trace[1:])
    return coefficients(parents, branches), emissions(parents, trace, profiles)


def geometric(rho):
    return lambda d: (1 - rho) * rho**(d - 1)


def finite(*weights):
    return lambda d: weights[d - 1] if d <= len(weights) else Q(0)


GEOMETRIC = ((Q(1), (Q(1, 2), Q(1, 2)), 1, geometric(Q(2, 5))),)
TYPED = (
    (Q(2, 3), (Q(1, 5), Q(4, 5)), 1, finite(Q(1, 2), Q(1, 2))),
    (Q(1, 3), (Q(2, 3), Q(1, 3)), 2, geometric(Q(3, 4))),
)
FINE = ((Q(1), (Q(1, 2), Q(1, 2)), 1, finite(Q(1))),)


def direct_star(z, profiles):
    """Direct star likelihood via per-root-fragment offspring distributions."""
    number_tips = len(z)
    branches = [edge(value) for value in z]
    # A star uses the equally weighted stationary root as every surviving
    # fragment's ancestor. Here pi may differ by class.
    @lru_cache(maxsize=None)
    def star_block(group, words):
        total = Q(0)
        for mass, pi, speed, lengths in profiles:
            word_likelihood = Q(1)
            for column in zip(*words):
                per_base = Q(0)
                for a in (0, 1):
                    emission = prod((z[i]**speed if a == b else 0)
                                    + (1 - z[i]**speed) * pi[b]
                                    for i, b in zip(group, column))
                    per_base += pi[a] * emission
                word_likelihood *= per_base
            total += mass * lengths(len(words[0])) * word_likelihood
        return total

    @lru_cache(maxsize=None)
    def fresh_series(i, word):
        if not word:
            return Q(1)
        return branches[i][0] * first_fresh(i, word)

    @lru_cache(maxsize=None)
    def first_fresh(i, word):
        return sum(star_block((i,), (word[:d],)) * fresh_series(i, word[d:])
                   for d in range(1, len(word) + 1))

    @lru_cache(maxsize=None)
    def mortal_output(words):
        total = Q(0)
        for indicator in product((False, True), repeat=number_tips):
            matched = tuple(i for i, yes in enumerate(indicator) if yes)
            other = tuple(i for i, yes in enumerate(indicator) if not yes)
            factor = prod(branches[i][1] if not words[i]
                          else branches[i][3] * first_fresh(i, words[i]) for i in other)
            if not matched:
                total += factor
                continue
            factor *= prod(branches[i][2] for i in matched)
            for d in range(1, min(len(words[i]) for i in matched) + 1):
                tail = prod(fresh_series(i, words[i][d:]) for i in matched)
                total += factor * tail * star_block(matched, tuple(words[i][:d] for i in matched))
        return total

    no_output = prod(row[1] for row in branches)
    stationary = (1 - ROOT_CONTINUE) * prod(1 - row[0] for row in branches)

    @lru_cache(maxsize=None)
    def ordinary(words):
        total = Q(not any(words))
        for advance in product(*(range(len(seq) + 1) for seq in words)):
            if not any(advance):
                continue
            left = tuple(seq[:d] for seq, d in zip(words, advance))
            right = tuple(seq[d:] for seq, d in zip(words, advance))
            total += ROOT_CONTINUE * mortal_output(left) * ordinary(right)
        return total / (1 - ROOT_CONTINUE * no_output)

    def result(words):
        total = Q(0)
        for advance in product(*(range(len(seq) + 1) for seq in words)):
            left_mass = prod(fresh_series(i, seq[:d])
                             for i, (seq, d) in enumerate(zip(words, advance)))
            right = tuple(seq[d:] for seq, d in zip(words, advance))
            total += left_mass * ordinary(right)
        return stationary * total

    return result


def verify():
    small = ((), (0,), (1,), (0, 0), (0, 1), (1, 0))
    fixtures = (
        ((None, 0, 0), (Q(1), Q(1, 2), Q(2, 3)), small),
        # Binary refinement of a star, with the inner edge of time zero.
        ((None, 0, 0, 1, 1), (Q(1), Q(1), Q(2, 3), Q(1, 2), Q(3, 4)), small[:4]),
    )
    compared = 0
    for parents, trace, words in fixtures:
        tips = tuple(i for i in range(len(parents)) if i not in parents)
        z = tuple(trace[i] for i in tips)
        for profiles in (GEOMETRIC, TYPED, FINE):
            reference = direct_star(z, profiles)
            weights, emit = arithmetic(parents, trace, profiles)
            assert weights[1][()] > 0 and any(f < 0 for f in weights[1].values())
            for outcome in product(words, repeat=len(z)):
                assert likelihood(outcome, weights, emit) == reference(outcome), outcome
                compared += 1

    # Every long token is invisible in the empty observation kernel. Moving
    # all birth mass above the observed lengths preserves the empty likelihood.
    parents, trace, _ = fixtures[0]
    long_only = ((Q(1), (Q(1, 2), Q(1, 2)), 1, lambda d: Q(d == 7)),)
    long_weights, long_emit = arithmetic(parents, trace, long_only)
    reference = direct_star(trace[1:], long_only)
    for outcome in (((), ()), ((0,), (0, 1)), ((0, 1), ())):
        observed = likelihood(outcome, long_weights, long_emit)
        assert observed == reference(outcome)
        assert (observed > 0) == (not any(outcome))
        compared += 1

    # On a genuinely non-star binary tree, marginalize the last leaf over
    # short outputs. The omitted mass is at most the stationary length tail.
    parents, trace = (None, 0, 0, 1, 1), (Q(1), Q(1, 4), Q(2, 3), Q(1, 2), Q(3, 4))
    profiles = ((Q(1), (Q(2, 3), Q(1, 3)), 1, finite(Q(1, 3), Q(2, 3))),)
    weights, emit = arithmetic(parents, trace, profiles)
    pair = direct_star((trace[2], trace[1] * trace[3]), profiles)
    cutoff = 5
    count = 0
    for first, second in (((), ()), ((0,), (1,)), ((0, 0), (0,))):
        marginal = sum(likelihood((first, second, suffix), weights, emit)
                       for d in range(cutoff + 1) for suffix in product((0, 1), repeat=d))
        tail = ROOT_CONTINUE ** (cutoff // 2 + 1)
        exact = pair((first, second))
        assert marginal <= exact <= marginal + tail
        count += 1

    # Positive-time axis: the fixed unit-step coefficient would force equal ratios.
    trace = (Q(1), Q(1), Q(1, 2))
    weights, emit = arithmetic((None, 0, 0), trace, GEOMETRIC)
    axis = [likelihood(((0,) * d, ()), weights, emit) for d in range(5)]
    ratios = [right / left for left, right in zip(axis, axis[1:])]
    eta = ROOT_CONTINUE * edge(trace[-1])[1]
    rho = Q(2, 5)
    assert ratios == [eta * (1 - rho) / 2] + [(rho + eta * (1 - rho)) / 2] * 3
    print(f"{compared} exact comparisons against a positive offspring recursion")
    print(f"{count} non-star marginalization intervals and the unit-step axis checked")


if __name__ == "__main__":
    verify()
