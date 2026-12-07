"""Exact checks of labelled ancestry, mask lumping and the small-time coefficients."""

from collections import defaultdict, deque
from fractions import Fraction
from itertools import combinations

from verify import moves, multiply_row, reachable


def mask_state(carriers):
    return tuple(sorted((pool, sum(1 << site for site in {i for _, i in material}))
                        for pool, material in carriers))


def labelled_transitions(carriers, pair_rates, cut_rates):
    """A token identifies one sample at one site and remains in one carrier."""
    for left, right in combinations(carriers, 2):
        pool, a = left
        if pool == right[0]:
            target = (carriers - {left, right}) | {(pool, a | right[1])}
            yield target, pair_rates[pool]
    for carrier in carriers:
        pool, material = carrier
        for boundary, rate in enumerate(cut_rates[pool], 1):
            left = frozenset(token for token in material if token[1] < boundary)
            right = material - left
            if left and right and rate:
                target = (carriers - {carrier}) | {(pool, left), (pool, right)}
                yield target, rate


def check_lumpability():
    rates = {0: Fraction(3, 2), 1: Fraction(2, 3)}
    cuts = {0: (Fraction(1, 3), Fraction(1, 2)),
            1: (Fraction(2, 5), Fraction(3, 5))}
    for pools in ((0, 0), (0, 0, 1)):
        start = frozenset((pool, frozenset((sample, site) for site in range(3)))
                          for sample, pool in enumerate(pools))
        pending = deque([start])
        seen = {start}
        while pending:
            carriers = pending.popleft()
            by_mask = defaultdict(Fraction)
            for target, rate in labelled_transitions(carriers, rates, cuts):
                by_mask[mask_state(target)] += rate
                if target not in seen:
                    seen.add(target)
                    pending.append(target)
            assert dict(by_mask) == moves(mask_state(carriers), rates, cuts)


def check_coefficients():
    start, founder = ((0, 3), (0, 3)), ((0, 3),)
    for coal, cut in ((Fraction(1), Fraction(1, 2)), (Fraction(3, 5), Fraction(2, 3))):
        q = reachable(start, {0: coal}, {0: [cut]})
        q2 = {state: multiply_row(q[state], q) for state in q}
        assert q[start][founder] == coal
        assert q2[start][founder] == -coal * (coal + 3 * cut)
        coalesced = [state for state in q if sum(bool(a & 1) for _, a in state) == 1]
        for u in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)):
            first = u * q[start][founder]
            second = (u*u * q2[start][founder] / 2 + u*(1-u) * sum(
                q[start].get(state, 0) * q[state].get(founder, 0) for state in coalesced
            ))
            slope = (second - first * q2[start][founder] / (2 * coal)) / coal
            assert slope - coal*u*(1-u)/2 == cut*u*(1-u)/2


if __name__ == '__main__':
    check_lumpability()
    check_coefficients()
    print('Labelled carrier rates and independent generator coefficients agree.')
