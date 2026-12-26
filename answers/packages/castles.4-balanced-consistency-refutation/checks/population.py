#!/usr/bin/env python3
"""Population diagnostic for original CASTLES; no finite-data confidence claim."""
import argparse
import json
import math


def population(s, t, a, b, c, leaves=(30.0, 30.0, 30.0, 30.0)):
    if min(s, t, a, b, c, *leaves) <= 0:
        raise ValueError('All model parameters must be strictly positive.')
    x, y = math.exp(-s), math.exp(-t)
    q = x*y
    D = 3-2*q
    # expm1 avoids avoidable cancellation for short coalescent lengths.
    hs, ht = s+math.expm1(-s), t+math.expm1(-t)
    J, K, R = a*s+b*t, a*hs+b*ht, (1-x)*(1-y)
    delta = 3*(K+c*R)/D
    F = (delta+math.sqrt(delta*delta+4*c*delta/3))/2
    left = a*(1-x)+c*(x-q/3)-(1-q/3)*F/(s+t)
    right = b*(1-y)+c*(y-q/3)-(1-q/3)*F/(s+t)
    A, B, C = J*(D*J-3*K), c*(K+3*J*R), c*c*R
    threshold = (B+math.sqrt(B*B+4*A*C))/(2*A)
    return {
        'true_lengths': [J, *leaves],
        'population_lengths': [F, leaves[0]+left, leaves[1]+left,
                               leaves[2]+right, leaves[3]+right],
        'population_bias': [F-J, left, left, right, right],
        'matching_probability': 1-2*q/3,
        'nonmatching_internal_mean': c,
        'matching_internal_mean': c+delta,
        'bias_polynomial': (K+c*R)*(3*J+c)-D*J*J,
        'internal_rate_threshold': threshold,
        'threshold_convention': 'Multiply both a and b by lambda, keep c,s,t fixed.',
        'arithmetic': 'floating-point diagnostic; proof and exact checks are separate',
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('parameters', help='JSON with s,t,a,b,c; optional leaves list')
    args = parser.parse_args()
    with open(args.parameters) as f:
        result = population(**json.load(f))
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
