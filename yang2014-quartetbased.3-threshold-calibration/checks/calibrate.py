#!/usr/bin/env python3
"""Exact conditional calibration of Yang et al.'s four-taxon split filter.

This does not infer or certify the true topology. The target is 12|34.
Inputs are JC fidelities, a finite mixture of JC classes on that topology,
or observed counts of four-state patterns (keys are four digits 0--3).
"""
from __future__ import annotations
import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path


@dataclass(frozen=True)
class Scores:
    quartets: tuple[Q, Q, Q]
    residuals: tuple[tuple[Q, Q, Q], ...]

    @property
    def mean(self):
        return sum(map(min, self.residuals), Q(0)) / 4


def triple(a, b, c):
    return Q(3, 16) * (1 + 3*b*c - a*b - a*c - 2*a*b*c)


def jc_scores(a, b, c, d, t):
    """Closed formulas from the full JC law, with arbitrary five fidelities."""
    if any(not 0 <= z < 1 for z in (a, b, c, d, t)):
        raise ValueError("Each fidelity must lie in [0,1); finite positive lengths give (0,1).")
    P = a*b*c*d
    S = a*b*c + a*b*d + a*c*d + b*c*d
    A, B, C = a*b+c*d, a*c+b*d, a*d+b*c
    p = Q(3,64)*(1+3*A+9*P-t*(4*P+2*S+B+C))
    q = Q(3,64)*(1-A+P+t*(4*P-2*S+3*B-C))
    r = Q(3,64)*(1-A+P+t*(4*P-2*S+3*C-B))
    R = (
        (triple(a,b,c*t)-r, triple(a,b,d*t)-q, triple(a*t,c,d)-p),
        (triple(b,a,c*t)-q, triple(b,a,d*t)-r, triple(b*t,c,d)-p),
        (triple(c,d,a*t)-r, triple(c,d,b*t)-q, triple(c*t,a,b)-p),
        (triple(d,c,a*t)-q, triple(d,c,b*t)-r, triple(d*t,a,b)-p),
    )
    return Scores((p,q,r), R)


def scores_from_law(law):
    """Compute literal quartet and residual-event frequencies from a full law."""
    from itertools import combinations
    p = [Q(0), Q(0), Q(0)]
    R = [[Q(0)]*3 for _ in range(4)]
    for x, mass in law.items():
        for j, (a,b,c,d) in enumerate(((0,1,2,3),(0,2,1,3),(0,3,1,2))):
            if x[a] == x[b] and x[c] == x[d] and x[a] != x[c]:
                p[j] += mass
        for i in range(4):
            others = [j for j in range(4) if j != i]
            for j, pair in enumerate(combinations(others,2)):
                a,b = pair
                d = next(k for k in others if k not in pair)
                if x[a] == x[b] and x[i] != x[a] and x[i] != x[d]:
                    R[i][j] += mass
    return Scores(tuple(p),tuple(tuple(row) for row in R))


def mix_scores(classes):
    """Pool raw residual events before taking their minima."""
    weights = [Q(str(c['weight'])) for c in classes]
    if any(w < 0 for w in weights) or sum(weights) != 1:
        raise ValueError("Mixture weights must be nonnegative and sum exactly to one.")
    scores = [jc_scores(*(Q(str(x)) for x in c['fidelities'])) for c in classes]
    return Scores(tuple(sum((w*s.quartets[j] for w,s in zip(weights,scores)),Q(0))
                        for j in range(3)),
                  tuple(tuple(sum((w*s.residuals[i][j] for w,s in zip(weights,scores)),Q(0))
                              for j in range(3)) for i in range(4)))


def number(q):
    return {'exact':str(q),'decimal':float(q)}


def calibrate(scores, delta=Q(0)):
    if delta < 0:
        raise ValueError("The perturbation radius must be nonnegative.")
    T,q,r = scores.quartets
    F,m = max(q,r),scores.mean
    result = {
        'target':'12|34',
        'scope':'Conditional cutoff calibration; topology correctness is not certified.',
        'quartet_weights':{k:number(v) for k,v in zip(('12|34','13|24','14|23'),scores.quartets)},
        'pendant_mean':number(m),
        'error_delta':number(delta),
        'feasible':m > 0 and F < T,
    }
    if m <= 0:
        result['reason'] = 'The pendant mean is zero or negative; positive-mean theorem does not apply.'
        return result
    result['population_interval'] = {'lower_open':number(100*F/m),'upper_closed':number(100*T/m)}
    if not F < T:
        result['reason'] = 'A false split has weight at least the target; no common threshold separates them.'
        return result
    rho = m*(T-F)/(2*m+T+F)
    result['midpoint_c'] = number(50*(T+F)/m)
    result['supremal_box_radius'] = number(rho)
    result['robust_feasible'] = delta < rho
    if delta < m:
        result['robust_interval'] = {
            'lower_open':number(100*(F+delta)/(m-delta)),
            'upper_closed':number(100*(T-delta)/(m+delta)),
        }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--fidelities',nargs=5,metavar=('X1','X2','X3','X4','T'))
    group.add_argument('--counts',type=Path)
    group.add_argument('--mixture',type=Path)
    parser.add_argument('--error-delta',default='0')
    args = parser.parse_args()
    if args.fidelities:
        scores = jc_scores(*(Q(x) for x in args.fidelities))
    elif args.mixture:
        scores = mix_scores(json.loads(args.mixture.read_text()))
    else:
        counts = json.loads(args.counts.read_text())
        if not counts or any(len(k)!=4 or any(c not in '0123' for c in k) or
                             not isinstance(v,int) or v<0 for k,v in counts.items()):
            raise ValueError('Counts must map four-digit 0--3 patterns to nonnegative integers.')
        total = sum(counts.values())
        if total <= 0:
            raise ValueError('The total count must be positive.')
        scores = scores_from_law({tuple(map(int,k)):Q(v,total) for k,v in counts.items()})
    print(json.dumps(calibrate(scores,Q(args.error_delta)),indent=2))


if __name__ == '__main__':
    main()
