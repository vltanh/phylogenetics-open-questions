#!/usr/bin/env python3
"""Reproduce independent Challenge/Solution copies without invoking Lean."""
from pathlib import Path
import argparse, json, re

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ['Defs.lean', 'Main.lean', 'Applications.lean']

def expected():
    parts = []
    definitions = []
    for name in SOURCES:
        source = (ROOT / 'ReverseIndices' / name).read_text()
        definitions += re.findall(r'^def (\w+)', source, re.M)
        source = re.sub(r'^import .*\n', '', source, flags=re.M)
        source = source.replace('namespace ReverseIndices', 'namespace ReverseIndicesChallenge')
        source = source.replace('end ReverseIndices', 'end ReverseIndicesChallenge')
        parts.append(source.strip())
    solution = 'import Mathlib\n\n' + '\n\n'.join(parts) + '\n'
    blocks, names = [], []
    for block in solution.split('\n\n'):
        match = re.search(r'^(?:theorem|lemma) (\w+)', block, re.M)
        if match:
            names.append(match.group(1))
            start = block.index(':=', match.start())
            block = block[:start] + ':= by\n  sorry'
        blocks.append(block)
    challenge = '\n\n'.join(blocks)
    config = dict(challenge_module='ReverseIndices.Challenge',
                  solution_module='ReverseIndices.Solution',
                  theorem_names=['ReverseIndicesChallenge.' + n for n in names],
                  definition_names=['ReverseIndicesChallenge.' + n for n in definitions],
                  permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'],
                  enable_nanoda=True)
    return {'Solution.lean': solution, 'Challenge.lean': challenge,
            'comparator.json': json.dumps(config, indent=2) + '\n'}, names, definitions

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    files, names, definitions = expected()
    for name, content in files.items():
        path = ROOT / 'palomar/ReverseIndices' / name
        if args.check:
            assert path.read_text() == content, f'Interface drift: {name}'
        else:
            path.write_text(content)
    targets = json.loads((ROOT / 'scripts/targets.json').read_text())
    assert [t['name'] for t in targets] == names, 'Target manifest mismatch'
    for path in [*(ROOT / 'ReverseIndices').glob('*.lean'),
                 ROOT / 'palomar/ReverseIndices/Solution.lean']:
        content = re.sub(r'/\-.*?\-/', '', path.read_text(), flags=re.S)
        content = re.sub(r'--[^\n]*', '', content)
        assert not re.search(r'\b(sorry|admit|axiom|constant|native_decide)\b', content), path
    assert files['Challenge.lean'].count('  sorry') == len(names)
    print(f'{len(names)} matching independent targets; {len(definitions)} copied definitions; '
          'no source proof holes or custom axioms; Lean uncompiled')

if __name__ == '__main__':
    main()
