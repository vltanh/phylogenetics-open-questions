#!/usr/bin/env python3
"""Generate or audit independently stated Palomar targets and shared definitions.

The Challenge imports only Mathlib. All holes there are intentional problem
statements; the Solution imports the proof library. This source audit is not
Lean compilation, kernel checking, or Comparator validation.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ['Fourier', 'Prior', 'Scores', 'Empirical', 'Posterior', 'Failure']


def explicit_arguments(h):
    """Read the explicit top-level theorem binders, preserving Unicode names."""
    rest = h[len('theorem '):]
    rest = rest[rest.index(' '):]
    args=[]
    i=0
    pairs={'(':')','{':'}','[':']'}
    while i<len(rest):
        if rest[i].isspace(): i+=1; continue
        if rest[i]==':': break
        if rest[i] not in pairs: raise AssertionError(rest[i:i+60])
        opener=rest[i]; closer=pairs[opener]; depth=1; j=i+1
        while depth:
            if rest[j]==opener: depth+=1
            elif rest[j]==closer: depth-=1
            j+=1
        if opener=='(':
            names=rest[i+1:j-1].split(':',1)[0].strip().split()
            args.extend(names)
        i=j
    return ' '.join(args)


def targets():
    out=[]
    for module in MODULES:
        s=(ROOT/'LilyLongBranch'/f'{module}.lean').read_text()
        for name in re.findall(r'^theorem (\w+)',s,re.M):
            out.append((module,name,explicit_arguments(header(module,name))))
    return out



def header(module, name):
    text = (ROOT / 'LilyLongBranch' / f'{module}.lean').read_text()
    m = re.search(r'(?m)^theorem ' + re.escape(name) + r'\b', text)
    if not m:
        raise AssertionError(name)
    end = text.index(':= by', m.start())
    return text[m.start():end].rstrip()


def outputs():
    defs = (ROOT / 'LilyLongBranch/Defs.lean').read_text()
    shared = defs[defs.index('-- BEGIN SHARED DEFINITIONS'):
                  defs.index('-- END SHARED DEFINITIONS')+len('-- END SHARED DEFINITIONS')]
    preamble = '\n\nopen LilyLongBranch Filter\n\nnamespace LilyLongBranchChallenge\n\n'
    challenge = 'import Mathlib\n\n' + shared + preamble
    solution = 'import LilyLongBranch.Failure\n' + preamble
    for module, name, args in targets():
        h = header(module, name)
        challenge += h + ' := by\n  sorry\n\n'
        solution += h + ' := by\n  exact LilyLongBranch.' + name + (' ' + args if args else '') + '\n\n'
    challenge += 'end LilyLongBranchChallenge\n'
    solution += 'end LilyLongBranchChallenge\n'
    config = dict(challenge_module='LilyLongBranch.Challenge',
                  solution_module='LilyLongBranch.Solution',
                  theorem_names=['LilyLongBranchChallenge.'+n for _, n, _ in targets()],
                  definition_names=[],
                  permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'],
                  enable_nanoda=True)
    return {'Challenge.lean': challenge, 'Solution.lean': solution,
            'comparator.json': json.dumps(config, indent=2)+'\n'}


def audit_sources():
    for file in (ROOT/'LilyLongBranch').glob('*.lean'):
        text = file.read_text()
        # Comments and docstrings are removed before scanning executable tokens.
        text = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
        text = re.sub(r'--[^\n]*', '', text)
        assert not re.search(r'\b(sorry|admit|axiom)\b', text), file
    assert (ROOT/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    manifest = json.loads((ROOT/'lake-manifest.json').read_text())
    mathlib = next(x for x in manifest['packages'] if x['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for name, content in outputs().items():
        path = ROOT/'palomar/LilyLongBranch'/name
        if args.check:
            assert path.read_text() == content, f'{name} differs; run sync_targets.py'
        else:
            path.write_text(content)
    audit_sources()
    print(f'{len(targets())} target signatures and shared definitions match; source admissions absent')
    print('Lean compilation, kernel audit, Comparator and NanoDa are pending.')


if __name__ == '__main__':
    main()
