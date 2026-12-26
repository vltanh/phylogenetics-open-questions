#!/usr/bin/env python3
"""Independent cubic generator, exact inverse and boundary checks."""
from fractions import Fraction as F
from itertools import product
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import expm
import sympy as s

from recover import coordinate
from recover_joint import recover_joint, recover_length


def payload(M, beta, c, pi, counts, d):
    h = beta-c
    moments = [coordinate(M, a, beta, c, p, d) for p, a in zip(pi, counts)]
    return {'length_factorial_cumulants': list(map(str,
                [M*beta, M*(c*c-h*h), 2*M*(c**3+h**3)])),
            'means': [str(v[0]) for v in moments],
            'cross_length': [str(v[1]) for v in moments],
            'factorial_variance': [str(v[2]) for v in moments]}


def main():
    # Derive the closed factorial-moment generator from actual birth/death jumps.
    n, birth, death = s.symbols('n birth death')
    falling = [n, n*(n-1), n*(n-1)*(n-2)]
    expected = [(birth-death)*falling[0],
                2*(birth-death)*falling[1]+2*birth*falling[0],
                3*(birth-death)*falling[2]+6*birth*falling[1]]
    for f, target in zip(falling, expected):
        generator = birth*n*(f.subs(n, n+1)-f)+death*n*(f.subs(n, n-1)-f)
        assert s.expand(generator-target) == 0
    generator_cases = 0
    for M, (b, m) in product([1, 2, 5, 17], [(0.2, 0.7), (0.6, 0.6),
                                           (0.7, 0.2), (0.3, 0), (0, 0.3),
                                           (0.5, 0.50000001)]):
        A = np.array([[b-m, 0, 0], [2*b, 2*(b-m), 0], [0, 6*b, 3*(b-m)]])
        f1, f2, f3 = expm(A) @ np.array([M, M*(M-1), M*(M-1)*(M-2)])
        k2, k3 = f2-f1*f1, f3-3*f2*f1+2*f1**3
        beta = math.sqrt(2*k3/f1-3*(k2/f1)**2)
        c = (beta+k2/f1)/2
        expected_beta = math.exp(b-m)
        expected_c = b if b == m else b*math.expm1(b-m)/(b-m)
        assert np.allclose([beta, c, f1/beta], [expected_beta, expected_c, M],
                           rtol=2e-10, atol=2e-10)
        generator_cases += 1

    inverse_cases = 0
    for beta, c in [(F(1,2), F(1,2)), (F(1), F(1,3)),
                    (F(3,2), F(3,4)), (F(3,2), F(1,2))]:
        for pi, counts in [([F(1,3),F(2,3)], [1,4]),
                           ([F(0),F(1)], [2,3]),
                           ([F(0),F(1)], [0,5]),
                           ([F(1,4),F(1,4),F(1,2)], [2,1,2]),
                           ([F(1)], [5])]:
            data = payload(F(5), beta, c, pi, counts, F(1,10))
            result = recover_joint(data)
            assert F(result['M']) == 5 and F(result['beta']) == beta and F(result['c']) == c
            assert list(map(F, result['reset_probabilities'])) == pi
            assert list(map(F, result['ancestral_counts'])) == counts
            if result['status'] == 'identified':
                assert F(result['attenuation']) == F(1,10)
            else:
                assert pi in ([F(0),F(1)], [F(1)])
            inverse_cases += 1
    # A zero-substitution, zero-deletion case is physically admissible.
    data = payload(F(3), F(3,2), F(1,2), [F(1,3), F(2,3)], [1,2], F(1))
    result = recover_joint(data)
    assert float(result['mu_t']) == 0 and abs(float(result['nu_t'])) < 1e-60
    inverse_cases += 1
    irrational = {'length_factorial_cumulants': ['4','-4/3','8/3'],
                  'means':['2','2'], 'cross_length':['-2/3','-2/3'],
                  'factorial_variance':['-11/24','-11/24']}
    result = recover_joint(irrational)
    assert result['attenuation_exact'] == 'sqrt(1/8)'
    assert result['ancestral_counts'] == [2, 2]
    inverse_cases += 1
    # Tiny noninteger roots must be rejected even below the decimal tolerance.
    eps = F(1, 10**80)
    invalid_counts = payload(F(5), F(1), F(1,3), [F(1,3),F(2,3)],
                             [1+eps,4-eps], F(1,10))
    try:
        recover_joint(invalid_counts)
    except ValueError:
        pass
    else:
        raise AssertionError('tiny noninteger count was not rejected exactly')
    empty = {'length_factorial_cumulants':[0,0,0], 'means':[0,0],
             'cross_length':[0,0], 'factorial_variance':[0,0]}
    assert recover_joint(empty)['status'] == 'empty_ancestor'
    invalid = [dict(length_factorial_cumulants=[1,0,0]),
               dict(length_factorial_cumulants=[1,0,1]),
               dict(length_factorial_cumulants=['1/2',-1,4]),
               dict(length_factorial_cumulants=[2,-4,16])]
    rejected = 0
    for data in invalid:
        try:
            recover_length(data)
        except ValueError:
            rejected += 1
    assert rejected == len(invalid)
    example = payload(F(5), F(1), F(1,3), [F(1,3),F(2,3)], [1,4], F(1,10))
    assert json.loads((Path(__file__).with_name('joint_example.json')).read_text()) == example
    print(f'Passed {generator_cases} independent cubic-generator recoveries, '
          f'{inverse_cases} joint exact-moment inverses, empty-root classification and '
          f'{rejected} invalid length inputs plus exact tiny-noninteger rejection.')


if __name__ == '__main__':
    main()
