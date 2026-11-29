#!/usr/bin/env python3
"""Generate standalone Palomar files from exact library source; --check is read-only.

The Challenge imports only Mathlib. It copies definitions and the elementary proofs
needed to construct actual experiments; none of those uses a target theorem.
The four target statements are extracted verbatim. Only their proof bodies differ.
This synchronizer is a static source check, not the Lean Comparator or compiler.
"""
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / 'ErasureBasin'
DEST = ROOT / 'palomar' / 'ErasureBasin'
TARGETS = [
    ('Algebra', 'pointwise_tensor_bound', 'hL hbound hf hg'),
    ('Tensor', 'tensorization', 'hL hbound E F'),
    ('Erasure', 'pairTV_square_le', 'hL hbound E i j'),
    ('Basin', 'erasure_broadcast_bound',
     'hL hbound hr0 M hr b hγ0 hγ1 hbasin ht0 ht1 hstart n i j'),
]


def read(module):
    return (LIB / f'{module}.lean').read_text()


def prefix(module, marker=None):
    text = read(module)
    start = text.index('namespace ErasureBasin\n')
    if marker is None:
        return text[start:].strip() + '\n'
    stop = text.index(marker)
    return text[start:stop].rstrip() + '\n\nend ErasureBasin\n'


def signature(module, name):
    text = read(module)
    start = text.index(f'theorem {name} ')
    stop = text.index(' := by\n', start)
    return text[start:stop]


def expected():
    chunks = [
        prefix('Defs'),
        prefix('Algebra', '/-- The elementary scalar step'),
        prefix('Tensor', '/-- Global quadratic tensorization.'),
        prefix('Experiments', 'theorem tensorPower_factor '),
        prefix('Erasure', 'theorem pairTV_nonneg '),
    ]
    basin = read('Basin')
    tree = basin[basin.index('def TreeObs '):basin.index('/-- A finite, directly checkable')]
    chunks.append('namespace ErasureBasin\n\n'
                  'variable {I X : Type*} [Fintype I] [Fintype X]\n\n'
                  + tree.rstrip() + '\n\nend ErasureBasin\n')
    shared = '\n'.join(chunks)
    header = ('import Mathlib\n\n'
              '/-! Standalone challenge. Four intentional target holes.\n'
              'Shared finite constructions are copied from the library.\n'
              'Source-audited draft; not compiled or kernel verified. -/\n\n'
              'noncomputable section\nopen scoped BigOperators\n\n'
              '-- BEGIN SHARED DEFINITIONS AND CONSTRUCTIONS\n')
    challenge = header + shared + '-- END SHARED DEFINITIONS AND CONSTRUCTIONS\n\n'
    common = ('namespace ErasureBasinChallenge\n\nopen ErasureBasin\n\n'
              'variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]\n\n')
    challenge += common
    solution = ('import ErasureBasin.Main\n\n'
                '/-! Four matching target proofs; source-audited, not compiled. -/\n\n'
                'noncomputable section\nopen scoped BigOperators\n\n') + common
    for module, name, args in TARGETS:
        decl = signature(module, name)
        challenge += decl + ' := by\n  sorry\n\n'
        solution += decl + f' := by\n  exact ErasureBasin.{name} {args}\n\n'
    challenge += 'end ErasureBasinChallenge\n'
    solution += 'end ErasureBasinChallenge\n'
    assert len(re.findall(r'\bsorry\b', challenge)) == 4
    assert not re.search(r'\b(sorry|admit)\b', solution)
    return {'Challenge.lean': challenge, 'Solution.lean': solution}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    DEST.mkdir(parents=True, exist_ok=True)
    for name, text in expected().items():
        path = DEST / name
        if args.check:
            if not path.exists() or path.read_text() != text:
                raise SystemExit(f'{path}: differs; run the synchronizer without --check')
            print(f'{name}: shared definitions and target statements match library source')
        else:
            path.write_text(text)
            print(f'{name}: generated')


if __name__ == '__main__':
    main()
