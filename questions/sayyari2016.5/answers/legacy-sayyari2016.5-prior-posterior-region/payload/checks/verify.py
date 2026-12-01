#!/usr/bin/env python3
"""Exact finite-prior checks and independent floating-point inverse replay."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import json
import math

from prior_region import posterior_from_prior, witness


def exact_posterior(counts, rs, weights):
    n = sum(counts)
    # Literal MSC quartet probabilities, independently of moment coordinates.
    ev = [sum(w*(r/(r+2))**c*(Q(1)/(r+2))**(n-c)
              for r,w in zip(rs,weights)) for c in counts]
    return [q/sum(ev) for q in ev], ev


def main():
    rng = Random(59162016)
    exact_cases = inverse_cases = floating_cases = 0
    for counts in product(range(1,9), repeat=3):
        if not counts[0] > counts[1] > counts[2]:
            continue
        a, b = counts[0]-counts[2], counts[1]-counts[2]
        for _ in range(10):
            rs = [Q(rng.randrange(4,25),4) for _ in range(rng.randrange(1,9))]
            ws = [Q(rng.randrange(1,10)) for _ in rs]
            post, ev = exact_posterior(counts,rs,ws)
            x,y = post[1]/post[2],post[0]/post[2]
            lo,hi = min(rs),max(rs)
            assert y**b >= x**a
            assert lo**b <= x <= hi**b
            if lo < hi:
                # Chord endpoints have rational powers because coordinates are r**b.
                upper = ((hi**b-x)*lo**a+(x-lo**b)*hi**a)/(hi**b-lo**b)
                assert y <= upper
            assert post[0] >= post[1] >= post[2] > 0
            assert sum(post) == 1
            exact_cases += 1
        # Inverse Bayes is checked independently with rational odds and actual likelihood.
        for r0,r1,w in product([Q(1),Q(3,2)],[Q(2),Q(3)],[Q(0),Q(1,4),Q(1,2),Q(1)]):
            H0,H1 = r0**counts[2]/(r0+2)**sum(counts),r1**counts[2]/(r1+2)**sum(counts)
            post,_ = exact_posterior(counts,[r0,r1],[(1-w)/H0,w/H1])
            x,y = (1-w)*r0**b+w*r1**b,(1-w)*r0**a+w*r1**a
            assert post == [y/(1+x+y),x/(1+x+y),Q(1)/(1+x+y)]
            inverse_cases += 1
    for _ in range(120):
        c = rng.uniform(0,3)
        counts=[c+rng.uniform(3.1,5),c+rng.uniform(.1,3),c]
        atoms=[rng.uniform(0,.4),rng.uniform(.4,.8),rng.uniform(.8,1.2)]
        weights=[rng.random() for _ in atoms]
        target=posterior_from_prior(counts,atoms,weights)
        result=witness(counts,target,lower=0,upper=1.3)
        assert result['max_absolute_replay_error'] < 2e-10
        assert min(result['prior_masses']) >= 0
        assert abs(sum(result['prior_masses'])-1) < 1e-12
        assert max(result['branch_lengths']) <= 1.3+1e-10
        floating_cases += 1
    # The middle topology may receive more than 1/3, but never overtake the first.
    p=posterior_from_prior([8,6,1],[.2],[1])
    assert p[0] > p[1] > p[2]
    # Outside-region vectors reject even though they have the correct coordinate order.
    try:
        witness([12,7,2],[.45,.40,.15])
        raise AssertionError('infeasible posterior accepted')
    except ValueError:
        pass
    print(json.dumps({'exact_prior_cases':exact_cases,'exact_inverse_cases':inverse_cases,
                      'fractional_count_inverse_replays':floating_cases,'status':'passed'},indent=2))


if __name__=='__main__':
    main()
