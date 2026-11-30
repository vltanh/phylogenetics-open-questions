#!/usr/bin/env python3
"""Sparse exact residuals for complete SBD and ATR linear constraints.
Input JSON: {"pi": ["1/4", ...], "counts": {"0,1,2": 7, ...}}.
For --variable-composition, a state count may replace pi. ATR requires at least
three states. These residuals are not a calibrated statistical acceptance test.
"""
import argparse
import json
from fractions import Fraction
from pathlib import Path


def residuals(pi, counts, model="sbd", variable=False):
    pi = tuple(Fraction(x) for x in pi)
    if not pi or any(x <= 0 for x in pi) or sum(pi) != 1:
        raise ValueError('pi must be positive and sum exactly to one')
    if model not in ('sbd', 'atr'):
        raise ValueError('model must be sbd or atr')
    if model == 'atr' and len(pi) < 3:
        raise ValueError('the complete ATR characterization supplied here requires at least three states')
    data = {tuple(map(int, x.split(','))): Fraction(c) for x, c in counts.items()}
    if not data:
        raise ValueError('at least one pattern is required')
    n = len(next(iter(data)))
    if n == 0 or any(len(x) != n for x in data):
        raise ValueError('patterns must have the same positive number of taxa')
    if any(a < 0 or a >= len(pi) for x in data for a in x):
        raise ValueError('pattern state is outside the alphabet')
    if any(c < 0 for c in data.values()) or sum(data.values()) <= 0:
        raise ValueError('counts must be nonnegative, with positive total')
    total = sum(data.values())
    marg = [[sum(c for x, c in data.items() if x[i] == a) / total
             for a in range(len(pi))] for i in range(n)]
    singleton = ([[str(marg[i][a]-marg[0][a]) for a in range(len(pi)-1)] for i in range(1,n)]
                 if variable else [[str(marg[i][a]-pi[a]) for a in range(len(pi)-1)] for i in range(n)])
    result = {'taxa': n, 'states': len(pi), 'total_count': str(total),
              'model': model, 'composition': 'variable' if variable else 'fixed',
              'singleton_residuals': singleton,
              'interpretation': 'Exact empirical linear-constraint residuals; not a hypothesis-test decision.'}
    if variable:
        result['singleton_reference_taxon'] = 0
    if model == 'atr':
        pairs = {}
        for i in range(n):
            for j in range(i+1,n):
                joint = {}
                for x,c in data.items():
                    joint[x[i],x[j]] = joint.get((x[i],x[j]),0)+c
                pairs[f'{i},{j}'] = {f'{a},{b}':str((joint.get((a,b),0)-joint.get((b,a),0))/total)
                                    for a in range(len(pi)) for b in range(a+1,len(pi))}
        result['pair_symmetry_residuals'] = pairs
        result['complete_constraint_family'] = ('common_singletons_and_symmetric_pairs' if variable
                                                 else 'fixed_singletons_and_symmetric_pairs')
        result['all_constraints_zero'] = (all(Fraction(v)==0 for row in singleton for v in row)
            and all(Fraction(v)==0 for pair in pairs.values() for v in pair.values()))
    elif not variable and pi == (Fraction(1,2), Fraction(1,2)):
        patterns = set(data) | {tuple(1-a for a in x) for x in data}
        pair_differences = {}
        for x in sorted(patterns):
            y = tuple(1-a for a in x)
            if x < y:
                pair_differences[','.join(map(str,x))] = str((data.get(x,0)-data.get(y,0))/total)
        result['complete_constraint_family'] = 'global_complement_symmetry'
        result['complement_residuals'] = pair_differences
        result['all_constraints_zero'] = all(Fraction(v) == 0 for v in pair_differences.values())
    else:
        result['complete_constraint_family'] = 'common_singleton_marginals' if variable else 'fixed_singleton_marginals'
        result['all_constraints_zero'] = all(Fraction(v) == 0 for row in singleton for v in row)
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('json_path', type=Path)
    ap.add_argument('--model', choices=['sbd','atr'], default='sbd')
    ap.add_argument('--variable-composition', action='store_true')
    args = ap.parse_args()
    data = json.loads(args.json_path.read_text())
    if 'pi' in data:
        pi = data['pi']
    elif args.variable_composition and isinstance(data.get('states'),int) and data['states'] >= 2:
        pi = [Fraction(1,data['states'])]*data['states']
    else:
        ap.error('supply pi, or supply states with --variable-composition')
    print(json.dumps(residuals(pi, data['counts'], args.model, args.variable_composition), indent=2))

if __name__ == '__main__':
    main()
