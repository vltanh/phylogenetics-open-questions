#!/usr/bin/env python3
"""Exact cherry-count laws and certified comparison bounds (standard library)."""
from fractions import Fraction as F
from collections import defaultdict
import argparse
import json


def advance(p, n, denominator):
    q = defaultdict(F)
    for cherries, probability in p.items():
        increase = F(n - 2 * cherries, denominator)
        assert 0 <= increase <= 1
        q[cherries] += (1 - increase) * probability
        q[cherries + 1] += increase * probability
    return {k: v for k, v in q.items() if v}


def laws(max_leaves):
    if max_leaves < 4:
        raise ValueError('at least four leaves are required')
    result = {name: {} for name in ('root_y', 'unroot_y', 'root_p', 'unroot_p')}
    for model in ('y', 'p'):
        result['root_' + model][2] = {1: F(1)}
        result['unroot_' + model][4] = {2: F(1)}
        for n in range(2, max_leaves):
            p = result['root_' + model][n]
            result['root_' + model][n + 1] = advance(p, n, n if model == 'y' else 2*n - 1)
        for n in range(4, max_leaves):
            p = result['unroot_' + model][n]
            result['unroot_' + model][n + 1] = advance(p, n, n if model == 'y' else 2*n - 3)
    return result


def tv(p, q):
    return sum((abs(p.get(k, F(0)) - q.get(k, F(0))) for k in p.keys() | q.keys()), F(0))/2


def summary(n, distributions=None):
    d = laws(n) if distributions is None else distributions
    dy = tv(d['root_y'][n], d['unroot_y'][n])
    du = tv(d['root_p'][n], d['unroot_p'][n])
    upper = F(4, (n-1)*(n-2))
    lower = F(2*n*(n-1), (2*n-5)*(2*n-3)*(n-2))
    return dict(leaves=n, yule_tv=str(dy), yule_upper=str(upper),
                pda_lower=str(lower), pda_tv=str(du),
                comparison=dy <= upper < lower <= du)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('leaves', type=int)
    args = parser.parse_args()
    print(json.dumps(summary(args.leaves), indent=2))
