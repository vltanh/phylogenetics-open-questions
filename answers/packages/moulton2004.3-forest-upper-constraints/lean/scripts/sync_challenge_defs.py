#!/usr/bin/env python3
"""Generate/check independent Challenge and aligned Solution from source declarations.

The Challenge imports only Mathlib. Definitions and elementary construction lemmas
are copied verbatim; it does not import a ForestUpper proof module.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parent.parent
PACKAGE = ROOT / 'palomar' / 'ForestUpper'
TARGETS = [
    ('Main.lean', 'completion_laminar', 'F'),
    ('Main.lean', 'hasUpper_iff_compatible', 'Fs'),
    ('FixedPartition.lean', 'fixedPartition_iff', 'hne hpart r hr hroot hproper'),
    ('FixedPartition.lean', 'unionForest_le_upper', 'hne hpart hcompat hG'),
    ('RankZero.lean', 'forest_upper_rankZero_reduction', 'Fs'),
    ('RankZero.lean', 'one_nonsingleton_common_upper', 'Ps hsimple'),
]


def section(source, start, end):
    return source[source.index(start):source.index(end)].rstrip() + '\n\n'


def build():
    defs = (ROOT / 'ForestUpper' / 'Defs.lean').read_text()
    main = (ROOT / 'ForestUpper' / 'Main.lean').read_text()
    rank = (ROOT / 'ForestUpper' / 'RankZero.lean').read_text()
    shared = section(defs, '-- BEGIN SHARED DEFINITIONS', '-- END SHARED DEFINITIONS')
    helpers = 'namespace ForestUpper\nvariable {α : Type*}\n\n'
    helpers += section(main, 'lemma apart_symm', 'lemma separates_symm')
    helpers += section(main, 'theorem constraints_valid', '/-- A genuine forest')
    helpers += section(rank, 'lemma singleton_apart', 'lemma atom_partition_convex')
    helpers += section(rank, 'def OneNonsingleton', 'theorem one_nonsingleton_common_upper')
    helpers += 'end ForestUpper\n\n'
    prefix = 'open ForestUpper\nnamespace ForestUpperChallenge\nvariable {α : Type*}\n\n'
    challenge = 'import Mathlib\n\n' + shared + helpers + prefix
    solution = 'import ForestUpper.FixedPartition\nimport ForestUpper.RankZero\n\n' + prefix
    names = []
    for source, name, args in TARGETS:
        s = (ROOT / 'ForestUpper' / source).read_text()
        first = s.index('theorem ' + name)
        stop = s.index(' := by', first)
        statement = s[first:stop]
        challenge += statement + ' := by\n  sorry\n\n'
        solution += statement + ' := by\n  exact ForestUpper.' + name + ' ' + args + '\n\n'
        names.append('ForestUpperChallenge.' + name)
    challenge += 'end ForestUpperChallenge\n'
    solution += 'end ForestUpperChallenge\n'
    config = dict(challenge_module='ForestUpper.Challenge', solution_module='ForestUpper.Solution',
                  theorem_names=names, definition_names=[],
                  permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'], enable_nanoda=True)
    return {'Challenge.lean': challenge, 'Solution.lean': solution,
            'comparator.json': json.dumps(config, indent=2) + '\n'}


def main_cli():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check', action='store_true')
    args = p.parse_args()
    for name, content in build().items():
        path = PACKAGE / name
        if args.check:
            if path.read_text() != content:
                raise SystemExit('Mismatch: ' + str(path))
        else:
            path.write_text(content)
    # Literal source-level check, not a replacement for Lean's kernel/axiom audit.
    for path in [*(ROOT / 'ForestUpper').glob('*.lean'), PACKAGE / 'Solution.lean']:
        text = path.read_text()
        if re.search(r'\b(sorry|admit|axiom)\b', re.sub(r'/\-.*?\-/', '', text, flags=re.S)):
            raise SystemExit('Proof hole or added axiom token: ' + str(path))
    print('Independent definitions and six target statements align; proof sources have no holes/added axioms. Not a Lean compilation.')

if __name__ == '__main__':
    main_cli()
