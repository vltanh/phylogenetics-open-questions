#!/usr/bin/env python3
"""Joint population-moment inverse with no known length or indel parameters.

Inputs are exact rational factorial cumulants of length (orders 1, 2, 3),
plus the three per-symbol arrays accepted by recover.py. Integer length,
simplex membership and length/indel feasibility are checked exactly. Logarithms
and any irrational substitution attenuation are evaluated at high precision.
This is not a procedure for fitting noisy sample moments.
"""
import argparse
from decimal import Decimal, localcontext
import json
from pathlib import Path

from recover import D, F, fraction_sqrt, recover


def length_cumulants(data):
    if 'length_factorial_cumulants' in data:
        values = list(map(F, data['length_factorial_cumulants']))
        if len(values) != 3:
            raise ValueError('supply three length factorial cumulants')
        return values
    values = list(map(F, data['length_raw_moments']))
    if len(values) != 3:
        raise ValueError('supply three ordinary raw length moments')
    mean, raw2, raw3 = values
    factorial2, factorial3 = raw2-mean, raw3-3*raw2+2*mean
    return mean, factorial2-mean*mean, factorial3-3*factorial2*mean+2*mean**3


def recover_length(data, precision=70):
    mean, k2, k3 = length_cumulants(data)
    if mean <= 0:
        raise ValueError('nonempty ancestor requires positive mean length')
    discriminant = 2*k3/mean-3*(k2/mean)**2
    if discriminant <= 0:
        raise ValueError('length cumulants require a strictly positive discriminant')
    beta = fraction_sqrt(discriminant)
    # A rational mean and an integer ancestral length force rational beta.
    if beta is None:
        raise ValueError('rational moments with irrational beta cannot have integer ancestral length')
    M = mean/beta
    if M <= 0 or M.denominator != 1:
        raise ValueError('length cumulants imply a nonpositive or noninteger ancestor length')
    c = (beta+k2/mean)/2
    if c < 0 or beta > 1+c:
        raise ValueError('length cumulants imply negative insertion or deletion')
    h = beta-c
    if (M*beta, M*(c*c-h*h), 2*M*(c**3+h**3)) != (mean, k2, k3):
        raise ValueError('length cumulants do not reconstruct exactly')
    with localcontext() as ctx:
        ctx.prec = precision
        if beta == 1:
            birth = death = D(c)
        elif beta == 1+c:
            birth, death = D(beta).ln(), Decimal(0)
        else:
            log_beta = D(beta).ln()
            birth = D(c/(beta-1))*log_beta
            death = birth-log_beta
        return M, beta, c, birth, death


def recover_joint(data, precision=70):
    mean, k2, k3 = length_cumulants(data)
    arrays = [list(map(F, data[key])) for key in
              ('means', 'cross_length', 'factorial_variance')]
    if not arrays[0] or len({len(a) for a in arrays}) != 1:
        raise ValueError('three nonempty count arrays must have equal lengths')
    if sum(arrays[0]) != mean or sum(arrays[1]) != k2:
        raise ValueError('count arrays disagree with the length mean or second cumulant')
    if mean == 0:
        if k2 != 0 or k3 != 0 or any(v != 0 for a in arrays for v in a):
            raise ValueError('zero mean length requires the empty-ancestor zero moment vector')
        return {'status': 'empty_ancestor', 'M': 0, 'ancestral_counts': [0]*len(arrays[0]),
                'reset_probabilities': None, 'lambda_t': None, 'mu_t': None, 'nu_t': None,
                'reason': 'empty ancestor is absorbing; all rates and composition are invisible'}
    M, beta, c, birth, death = recover_length(data, precision)
    if c == 0:
        raise ValueError('zero insertion needs the separate higher-count-moment boundary inverse')
    with localcontext() as ctx:
        ctx.prec = precision
        payload = data | {'M': str(M), 'beta': str(beta), 'c': str(c), 'mu_t': str(death)}
        result = recover(payload, precision)
        if result['status'] == 'identified':
            # Certify the integer counts against rational identities, independently
            # of the high-precision rounding used by the conditional inverse.
            pi = list(map(F, result['reset_probabilities']))
            counts = list(map(F, result['ancestral_counts']))
            delta = [u-M*beta*p for u, p in zip(arrays[0], pi)]
            contrast = [-v+2*p*k-p*p*k2 for p, k, v in zip(pi, arrays[1], arrays[2])]
            i = result['inverse_coordinate']
            A, B = M*pi[i]*(1-pi[i]), (1-2*pi[i])*delta[i]
            if A:
                sq = fraction_sqrt(B*B+4*A*contrast[i])
                if sq is None:
                    # For rational inputs and integer counts, irrational d forces
                    # every rational contrast delta=d*(a-M*pi) to vanish exactly.
                    if any(v != 0 or a != M*p for v, a, p in zip(delta, counts, pi)):
                        raise ValueError('irrational attenuation is incompatible with exact integer counts')
                    d2, d_exact = contrast[i]/A, None
                    result['attenuation_exact'] = f'sqrt({d2})'
                else:
                    d_exact = (sq-B)/(2*A)
                    d2 = d_exact*d_exact
                    result['attenuation_exact'] = str(d_exact)
            else:
                d_exact = contrast[i]/delta[i]
                d2 = d_exact*d_exact
                result['attenuation_exact'] = str(d_exact)
            if any(a.denominator != 1 or a < 0 or a > M for a in counts) or sum(counts) != M:
                raise ValueError('ancestral counts fail exact integer/length constraints')
            for p, a, v, target in zip(pi, counts, delta, contrast):
                if d_exact is not None and v != d_exact*(a-M*p):
                    raise ValueError('ancestral counts fail the exact mean identity')
                if target != d2*(a*(1-p)**2+(M-a)*p*p):
                    raise ValueError('ancestral counts fail the exact second-moment identity')
            result['count_reconstruction'] = 'exact rational/algebraic identities and integer checks passed'
        result |= {'beta': str(beta), 'c': str(c), 'lambda_t': str(birth), 'mu_t': str(death),
                   'length_factorial_cumulants': list(map(str, (mean, k2, k3))),
                   'length_reconstruction': 'exact rational and positive-integer checks passed',
                   'rate_interpretation': 'scaled rates only; logarithms evaluated at stated precision',
                   'precision_digits': precision}
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('--precision', type=int, default=70)
    args = parser.parse_args()
    try:
        result = recover_joint(json.loads(args.input.read_text()), args.precision)
    except (KeyError, ValueError, ArithmeticError) as exc:
        parser.exit(2, f'invalid exact-moment input: {exc}\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
