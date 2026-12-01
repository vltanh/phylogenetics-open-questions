#!/usr/bin/env python3
"""Copy canonical definitions and exact theorem headers into independent interfaces."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = json.loads((ROOT/'scripts/targets.json').read_text())
PREAMBLE = 'open Filter MeasureTheory ProbabilityTheory\nopen scoped BigOperators Topology ProbabilityTheory\n'


def header(target):
    text = (ROOT/'StrideConsistency'/f'{target["module"]}.lean').read_text()
    start = re.search(r'^theorem '+re.escape(target['name'])+r'\b', text, re.M).start()
    stop = text.index(':= by', start)
    return text[start:stop].rstrip()


def expected():
    defs = (ROOT/'StrideConsistency/Defs.lean').read_text()
    a, b = defs.index('-- BEGIN SHARED DEFINITIONS'), defs.index('-- END SHARED DEFINITIONS')
    shared = defs[a:b+len('-- END SHARED DEFINITIONS')]
    opening = '\nnamespace StrideConsistencyChallenge\nopen StrideConsistency\nvariable {α : Type*} [DecidableEq α]\n\n'
    challenge = 'module\npublic import Mathlib\n\n@[expose] public section\n'+PREAMBLE+'\n'+shared+'\n'+opening
    solution = 'module\npublic import StrideConsistency.Main\n\n@[expose] public section\n'+PREAMBLE+opening
    audit = 'import StrideConsistency.Solution\n\n'
    for t in TARGETS:
        h = header(t)
        challenge += f'/-- {t["paper"]}. Independent proof target. -/\n{h} := by\n  sorry\n\n'
        solution += f'/-- {t["paper"]}. Exact interface, proved by the corresponding library theorem. -/\n{h} := by\n  exact {t["qualified"]} {t["arguments"]}\n\n'
        audit += f'#print axioms StrideConsistencyChallenge.{t["name"]}\n'
    challenge += 'end StrideConsistencyChallenge\n'
    solution += 'end StrideConsistencyChallenge\n'
    config = {'challenge_module':'StrideConsistency.Challenge',
              'solution_module':'StrideConsistency.Solution',
              'theorem_names':[f'StrideConsistencyChallenge.{t["name"]}' for t in TARGETS],
              'definition_names':[],
              'permitted_axioms':['propext','Quot.sound','Classical.choice'],
              'enable_nanoda':True}
    return {'palomar/StrideConsistency/Challenge.lean':challenge,
            'palomar/StrideConsistency/Solution.lean':solution,
            'palomar/StrideConsistency/comparator.json':json.dumps(config,indent=2)+'\n',
            'scripts/Audit.lean':audit}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check',action='store_true')
    args = ap.parse_args()
    for path, text in expected().items():
        f = ROOT/path
        if args.check:
            assert f.read_text() == text, path
        else:
            f.write_text(text)
    # Only intentional Challenge holes are permitted, and no custom axioms.
    for f in (ROOT/'StrideConsistency').glob('*.lean'):
        text = re.sub(r'/\-.*?\-/', '', f.read_text(), flags=re.S)
        text = re.sub(r'--[^\n]*','',text)
        assert not re.search(r'\b(sorry|admit|axiom)\b',text), f
    print(f'{len(TARGETS)} exact target headers and canonical definitions synchronized; source admission scan passed.')
    print('Lean elaboration, kernel audit, Comparator and NanoDa have not been run.')


if __name__ == '__main__':
    main()
