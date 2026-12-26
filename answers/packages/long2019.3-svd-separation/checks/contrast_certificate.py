#!/usr/bin/env python3
"""Exact contrast certificate for four aligned DNA sequences.

This is a distance certificate for the empirical tensor, not a significance test.
The partition A,C | G,T is fixed in advance; no biological claim is made from
a negative empirical contrast alone.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path


def read_fasta(path):
    records = []
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        if line.startswith('>'):
            records.append([line[1:], ''])
        elif records:
            records[-1][1] += line.upper()
        else:
            raise ValueError('FASTA sequence encountered before a header')
    if len(records) != 4:
        raise ValueError('Exactly four FASTA records are required')
    n = len(records[0][1])
    if n == 0 or any(len(s) != n for _, s in records):
        raise ValueError('Sequences must have the same positive length')
    if any(set(s)-set('ACGT') for _, s in records):
        raise ValueError('Only unambiguous A,C,G,T sites are supported')
    return records


def certificate(records):
    n = len(records[0][1])
    sign = {'A': 1, 'C': 1, 'G': -1, 'T': -1}
    signed_count = sum(sign[a]*sign[b] for a, b in zip(records[0][1], records[1][1]))
    value = Fraction(signed_count, n)
    bound = max(Fraction(0), -value/2)
    return {'sites': n, 'pair': [records[0][0], records[1][0]],
            'contrast': str(value), 'empirical_tv_lower_bound_to_PairGram': str(bound),
            'scope': 'Exact empirical-tensor distance certificate; not a p-value or population confidence bound.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fasta')
    args = parser.parse_args()
    print(json.dumps(certificate(read_fasta(args.fasta)), indent=2))
