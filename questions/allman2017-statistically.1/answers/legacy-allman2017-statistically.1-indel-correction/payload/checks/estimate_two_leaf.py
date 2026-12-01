#!/usr/bin/env python3
"""Invert hidden-ancestor moments or inspect independently replicated leaf pairs.

Usage:
  python checks/estimate_two_leaf.py --moments population.json
  python checks/estimate_two_leaf.py --ancestor-length 200 leaf_pairs.tsv

The TSV columns are leaf1 and leaf2. The common ancestral length is prescribed;
no ancestral sequence is supplied. The JSON keys are ancestor_length,
one_cross_moment, two_cross_moment, mean_length1, variance_length1,
mean_length2, variance_length2. Values may be numbers or fraction strings.

The exact population inverse has at most four label candidates. Finite samples
need not satisfy its equations exactly, so candidates are ranked by the residual
of the second cross moment. No automatic projection or claimed statistical
confidence is supplied. The source-reviewed theorem concerns population moments.
"""
import argparse
import csv
from fractions import Fraction
import json
from math import isfinite, sqrt

from estimate import signs
from verify import count_contrast


def gap_polynomial(m, d):
    total, power = 0.0, 1.0
    for g in range(m-1):
        total += (m-1-g)*power
        power *= d
    return total


def invert_moments(m, c1, c2, mean1, var1, mean2, var2, tolerance=1e-9):
    if not isinstance(m, int) or m < 2:
        raise ValueError('A prescribed common ancestral length >= 2 is required.')
    if not all(isfinite(value) for value in (c1, c2, mean1, var1, mean2, var2)):
        raise ValueError('All moments must be finite.')
    a = c1/m
    if a <= 0:
        raise ValueError('A positive first cross moment is required.')
    roots = []
    for mean, variance in ((mean1, var1), (mean2, var2)):
        s, v = mean/m, variance/m
        discriminant = 2*s-s*s-2*v
        if discriminant < -tolerance:
            raise ValueError('The length moments have no real Bernoulli parameter roots.')
        delta = sqrt(max(0.0, discriminant))
        pair = ((s-delta)/2, (s+delta)/2)
        if min(pair) < -tolerance or max(pair) > 1+tolerance:
            raise ValueError('The length-moment parameter roots lie outside [0,1].')
        # Only roundoff at an interval endpoint is corrected.
        roots.append(tuple(min(1.0, max(0.0, value)) for value in pair))
    d = (1-roots[0][0])*(1-roots[0][1])*(1-roots[1][0])*(1-roots[1][1])
    polynomial = gap_polynomial(m, d)
    h = c2/(a*a*polynomial)
    candidates = []
    seen = set()
    for p1, u1 in (roots[0], roots[0][::-1]):
        for p2, u2 in (roots[1], roots[1][::-1]):
            labels = (p1, u1, p2, u2)
            if labels in seen or p1*p2 <= 0:
                continue
            seen.add(labels)
            correlation = a/(p1*p2)
            if correlation > 1+tolerance:
                continue
            predicted_h = (1-u1)*(1-u2)
            predicted_c2 = a*a*predicted_h*polynomial
            residual = abs(predicted_c2-c2)
            candidates.append(dict(survival1=p1, insertion1=u1,
                                   survival2=p2, insertion2=u2,
                                   path_substitution_correlation=correlation,
                                   predicted_two_cross_moment=predicted_c2,
                                   absolute_moment_residual=residual,
                                   population_equations_match_within_roundoff=
                                   residual <= tolerance*max(1.0, abs(c2))))
    candidates.sort(key=lambda item: item['absolute_moment_residual'])
    return dict(ancestor_length=m, amplitude=a, shared_gap_parameter=d,
                recovered_no_insertion_product=h,
                unordered_branch_roots=roots, candidates=candidates,
                matching_population_candidates=sum(
                    item['population_equations_match_within_roundoff'] for item in candidates),
                interpretation='Population equations define the exact fiber; sample residuals are diagnostic.')


def empirical_moments(path, m):
    n = total1 = total2 = length1 = length2 = square1 = square2 = 0
    with open(path, newline='') as handle:
        for row in csv.DictReader(handle, delimiter='\t'):
            y1, y2 = signs(row['leaf1']), signs(row['leaf2'])
            n += 1
            total1 += count_contrast(y1, 1)*count_contrast(y2, 1)
            total2 += count_contrast(y1, 2)*count_contrast(y2, 2)
            length1 += len(y1)
            length2 += len(y2)
            square1 += len(y1)**2
            square2 += len(y2)**2
    if n == 0:
        raise ValueError('At least one independently replicated pair is required.')
    mean1, mean2 = Fraction(length1, n), Fraction(length2, n)
    values = (Fraction(total1, n), Fraction(total2, n), mean1,
              Fraction(square1, n)-mean1**2, mean2, Fraction(square2, n)-mean2**2)
    result = invert_moments(m, *(float(value) for value in values))
    result.update(replicates=n, observation='Independently replicated leaf pairs',
                  empirical_population_moments=[str(value) for value in values])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('pairs', nargs='?')
    parser.add_argument('--ancestor-length', type=int)
    parser.add_argument('--moments')
    args = parser.parse_args()
    if args.moments:
        with open(args.moments) as handle:
            data = json.load(handle)
        keys = ('one_cross_moment', 'two_cross_moment', 'mean_length1',
                'variance_length1', 'mean_length2', 'variance_length2')
        result = invert_moments(data['ancestor_length'],
                                *(float(Fraction(str(data[key]))) for key in keys))
    elif args.pairs and args.ancestor_length is not None:
        result = empirical_moments(args.pairs, args.ancestor_length)
    else:
        parser.error('Supply --moments JSON, or --ancestor-length m and a paired-leaf TSV.')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
