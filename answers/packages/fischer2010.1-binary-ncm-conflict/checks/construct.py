#!/usr/bin/env python3
"""Construct the smallest alignment in the proved S_N family for rational u.

All decisions and the reported likelihood ratio use exact rational/integer
arithmetic. Minimality is only within this family, not among all alignments.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path


def construct(u):
    if not 0 < u <= Fraction(1, 2):
        raise ValueError('u must satisfy 0 < u <= 1/2')
    c = 2*(1-u)**2
    if c <= 1:
        raise ValueError('this proved family requires 2(1-u)^2 > 1')
    a, b = u*c, c*c

    def succeeds(n):
        return a.numerator*pow(b.numerator,n) > a.denominator*pow(b.denominator,n)

    # b>1 proves monotonicity and termination. lo is known to fail, except at
    # the deliberately excluded N=0; hi is doubled until known to succeed.
    lo, hi = 0, 1
    while not succeeds(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if succeeds(mid):
            hi = mid
        else:
            lo = mid
    n = hi
    ratio = a*b**n
    patterns = ((1,2),(1,4),(2,4))
    alignment = {str(taxon): ''.join(str(int(taxon in pair)) for pair in patterns)*n
                 + str(int(taxon in (3,4))) for taxon in range(1,6)}
    return dict(u=str(u), N=n, columns=3*n+1,
                multiplicities={'chi12':n,'chi14':n,'chi24':n,'chi34':1},
                mp_tree={'cherries':[[1,2],[3,4]],'middle_leaf':5,'score':5*n+1},
                witness_tree={'cherries':[[1,2],[3,5]],'middle_leaf':4,'score':5*n+2},
                exact_likelihood_ratio=str(ratio), ratio_exceeds_one=ratio>1,
                minimality='smallest N >= 1 in the proved S_N family only',
                alignment=alignment)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--u',required=True,help='exact rational bound, e.g. 1/8 or 1/4')
    parser.add_argument('--output',type=Path,help='write JSON here instead of standard output')
    parser.add_argument('--fasta',type=Path,help='also write the resulting binary alignment as FASTA')
    args=parser.parse_args()
    try:
        report=construct(Fraction(args.u))
    except (ValueError,ZeroDivisionError) as error:
        parser.error(str(error))
    text=json.dumps(report,indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    else:
        print(text,end='')
    if args.fasta:
        args.fasta.write_text(''.join('>taxon_'+key+'\n'+seq+'\n'
                                     for key,seq in report['alignment'].items()))


if __name__=='__main__':
    main()
