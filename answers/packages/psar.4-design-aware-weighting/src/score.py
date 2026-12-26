#!/usr/bin/env python3
"""Exact design-aware scoring of deduplicated alignment ensembles.

Input probabilities are explicit complete finite proposal tables, not inferred
from a file's originating context. Outputs are estimators of a declared finite
model-relative target, not calibrated probabilities of biological correctness.
"""
from __future__ import annotations
import argparse
from fractions import Fraction as F
import json
from pathlib import Path


def rational(x):
    if isinstance(x, float):
        raise ValueError('Use rational strings or integers, not floating-point JSON numbers')
    return F(x)


class Design:
    def __init__(self, data):
        self.states = tuple(data['states'])
        if (not self.states or any(not isinstance(s,str) or not s for s in self.states)
                or len(set(self.states)) != len(self.states)):
            raise ValueError('states must be nonempty and unique')
        self.proposals, self.draws = [], []
        for comp in data['components']:
            if not set(comp['probabilities']) <= set(self.states):
                raise ValueError('Proposal table contains undeclared states')
            q = tuple(rational(comp['probabilities'].get(s, 0)) for s in self.states)
            if any(x < 0 for x in q) or sum(q) != 1:
                raise ValueError('Each complete proposal table must be a probability law')
            k = comp['draws']
            if isinstance(k, bool) or not isinstance(k, int) or k < 0:
                raise ValueError('draw counts must be nonnegative integers')
            self.proposals.append(q)
            self.draws.append(k)
        if not self.proposals:
            raise ValueError('At least one component is required')
        if 'target' in data:
            if not set(data['target']) <= set(self.states):
                raise ValueError('Target table contains undeclared states')
            self.target = tuple(rational(data['target'].get(s, 0)) for s in self.states)
        else:
            a = tuple(rational(x) for x in data['target_mixture'])
            if len(a) != len(self.proposals) or any(x < 0 for x in a) or sum(a) != 1:
                raise ValueError('Target mixture weights must form a probability law')
            self.target = tuple(sum(a[i]*self.proposals[i][j] for i in range(len(a)))
                                for j in range(len(self.states)))
        if any(x < 0 for x in self.target) or sum(self.target) != 1:
            raise ValueError('The complete target table must be a probability law')
        self.inclusion = tuple(1 - self._miss(j) for j in range(len(self.states)))
        uncovered = [s for s,p,pi in zip(self.states,self.target,self.inclusion) if p and not pi]
        if uncovered:
            raise ValueError('Positive target mass is unobservable: '+','.join(uncovered))
        self.weights = tuple(p/pi if pi else F(0) for p,pi in zip(self.target,self.inclusion))

    def _miss(self, j):
        result = F(1)
        for q,k in zip(self.proposals,self.draws):
            result *= (1-q[j])**k
        return result

    def score(self, observed, event):
        seen = set(observed)
        if not seen <= set(self.states):
            raise ValueError('An observed state is absent from the declared support')
        if not set(event) <= set(self.states):
            raise ValueError('Feature table contains undeclared states')
        if any(s in seen and pi == 0 for s,pi in zip(self.states,self.inclusion)):
            raise ValueError('An observed state has zero probability under the design')
        h = tuple(rational(event.get(s,0)) for s in self.states)
        if any(x < 0 or x > 1 for x in h):
            raise ValueError('Event/feature values must be in [0,1]')
        selected = [j for j,s in enumerate(self.states) if s in seen]
        numerator = sum((self.weights[j]*h[j] for j in selected),F(0))
        denominator = sum((self.weights[j] for j in selected),F(0))
        return {
            'distinct_count': len(selected),
            'exact_target': str(sum((p*x for p,x in zip(self.target,h)),F(0))),
            'ht_estimate': str(numerator),
            'self_normalized_estimate': str(numerator/denominator) if denominator else None,
            'distinct_mean': str(sum((h[j] for j in selected),F(0))/len(selected)) if selected else None,
            'state_inclusion': {s:str(x) for s,x in zip(self.states,self.inclusion)},
            'state_weight': {s:str(x) for s,x in zip(self.states,self.weights)},
            'interpretation': 'HT is unbiased under the declared independent design, but can exceed 1; the self-normalized ratio is bounded and generally biased.'
        }


def aligned_pairs(rows):
    """Residue-coordinate homology pairs in an ordinary gap-padded MSA."""
    if not rows or len({len(r) for r in rows}) != 1:
        raise ValueError('All rows must have equal length')
    pos = [0]*len(rows)
    result = set()
    for column in zip(*rows):
        for i,c in enumerate(column):
            if c != '-':
                pos[i] += 1
        live = [i for i,c in enumerate(column) if c != '-']
        for ii,i in enumerate(live):
            for j in live[ii+1:]:
                result.add((i,j,pos[i],pos[j]))
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    args=parser.parse_args()
    data=json.loads(args.input.read_text())
    design=Design(data)
    print(json.dumps(design.score(data['observed'],data['event']),indent=2))


if __name__=='__main__':
    main()
