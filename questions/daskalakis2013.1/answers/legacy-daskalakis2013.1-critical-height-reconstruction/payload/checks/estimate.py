#!/usr/bin/env python3
"""Reference fixed-block correlation calculator; tree assembly is a cited dependency."""
from pathlib import Path
from fractions import Fraction
import argparse
import json


def correlations(sequences, blocks, length, weights):
    if blocks < 1 or length < 1:
        raise ValueError('blocks and length must be positive')
    need = 2 * blocks * length
    if any(len(s) < need for s in sequences.values()):
        raise ValueError(f'each sequence needs a prefix of at least {need} sites')
    signatures = {name: [sum((weights[c] for c in seq[(2*i+1)*length:(2*i+2)*length]), Fraction())
                         for i in range(blocks)] for name, seq in sequences.items()}
    names = sorted(signatures)
    return [{'a': a, 'b': b,
             'correlation': str(sum((x*y for x,y in zip(signatures[a], signatures[b])), Fraction())
                                / (blocks*length))}
            for i,a in enumerate(names) for b in names[i+1:]]


def main():
    p = argparse.ArgumentParser()
    p.add_argument('input', help='JSON mapping taxon names to state strings')
    p.add_argument('--blocks', type=int, required=True)
    p.add_argument('--length', type=int, required=True)
    p.add_argument('--weights', help='JSON state-to-rational contrast map; default 0:-1, 1:1')
    a = p.parse_args()
    weights = json.loads(Path(a.weights).read_text()) if a.weights else {'0': '-1', '1': '1'}
    weights = {c: Fraction(v) for c,v in weights.items()}
    print(json.dumps(correlations(json.loads(Path(a.input).read_text()), a.blocks, a.length, weights), indent=2))


if __name__ == '__main__':
    main()
