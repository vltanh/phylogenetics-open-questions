#!/usr/bin/env python3
"""Mirror the Challenge definitions by library module and synchronize target statements.

The Challenge's independent modules depend on Mathlib and copy the definitions and
elementary proofs needed to construct experiments. Preserving module boundaries
lets Comparator check the generated recursive definitions against the library.
"""
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / 'ErasureBasin'
DEST = ROOT / 'palomar' / 'ErasureBasin'
PREFIX_MARKERS = {
    'Algebra': '/-- The elementary scalar step',
    'Tensor': '/-- Global quadratic tensorization.',
    'Experiments': 'theorem tensorPower_factor ',
    'Erasure': 'theorem pairTV_nonneg ',
}
TARGETS = [
    ('Algebra', 'pointwise_tensor_bound', 'hL hbound hf hg'),
    ('Tensor', 'tensorization', 'hL hbound E F'),
    ('Erasure', 'pairTV_square_le', 'hL hbound E i j'),
    ('Basin', 'erasure_broadcast_bound',
     'hL hbound hr0 M hr b hγ0 hγ1 hbasin ht0 ht1 hstart n i j'),
]


def read(module):
    return (LIB / f'{module}.lean').read_text()


def challenge_definitions():
    modules = {'Defs': read('Defs')}
    for module, marker in PREFIX_MARKERS.items():
        text = read(module)
        modules[module] = text[:text.index(marker)].rstrip() + '\n\nend ErasureBasin\n'
    basin = read('Basin')
    header = basin[:basin.index('theorem power_one_add_le')]
    trees = basin[basin.index('def TreeObs '):basin.index('/-- A finite, directly checkable')]
    modules['Basin'] = header + trees.rstrip() + '\n\nend ErasureBasin\n'
    return {f'ChallengeDefs/{module}.lean': text.replace('import ErasureBasin.',
                'import ErasureBasin.ChallengeDefs.', 1)
            for module, text in modules.items()}


def signature(module, name):
    text = read(module)
    start = text.index(f'theorem {name} ')
    stop = text.index(' := by\n', start)
    return text[start:stop]


def expected():
    common = ('namespace ErasureBasinChallenge\n\nopen ErasureBasin\n\n'
              'variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]\n\n')
    challenge = ('import ErasureBasin.ChallengeDefs.Basin\n\n'
                 '/-! Independent Challenge with four intentional target holes. -/\n\n'
                 'noncomputable section\nopen scoped BigOperators\n\n') + common
    solution = ('import ErasureBasin.Main\n\n'
                '/-! Four target proofs from the ErasureBasin library. -/\n\n'
                'noncomputable section\nopen scoped BigOperators\n\n') + common
    for module, name, args in TARGETS:
        decl = signature(module, name)
        challenge += decl + ' := by\n  sorry\n\n'
        solution += decl + f' := by\n  exact ErasureBasin.{name} {args}\n\n'
    challenge += 'end ErasureBasinChallenge\n'
    solution += 'end ErasureBasinChallenge\n'
    assert len(re.findall(r'\bsorry\b', challenge)) == 4
    assert not re.search(r'\b(sorry|admit)\b', solution)
    return {**challenge_definitions(), 'Challenge.lean': challenge, 'Solution.lean': solution}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for name, text in expected().items():
        path = DEST / name
        if args.check:
            if not path.exists() or path.read_text() != text:
                raise SystemExit(f'{path}: differs; run the synchronizer without --check')
            print(f'{name}: shared definitions and target statements match library source')
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
            print(f'{name}: generated')


if __name__ == '__main__':
    main()
