#!/usr/bin/env python3
"""Text-only package audit. Does not import, invoke, or compile Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT / 'palomar' / 'CorrelatedToB'
TARGETS = json.loads((ROOT / 'scripts' / 'targets.json').read_text())

def shared(text):
    return text.split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split('-- END SHARED DEFINITIONS', 1)[0]

def header(text, name):
    begin = text.index('theorem ' + name)
    return ' '.join(text[begin:text.index(':=', begin)].split())

def strip_comments(text):
    text = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)

def main():
    defs = (ROOT / 'CorrelatedToB' / 'Defs.lean').read_text()
    challenge = (PAL / 'Challenge.lean').read_text()
    solution = (PAL / 'Solution.lean').read_text()
    assert shared(defs) == shared(challenge), 'Definition block mismatch'
    for row in TARGETS:
        source = (ROOT / 'CorrelatedToB' / (row['module'] + '.lean')).read_text()
        expected = header(source, row['name'])
        assert expected == header(challenge, row['name']), row['name']
        assert expected == header(solution, row['name']), row['name']
    holes = re.findall(r'\bsorry\b', strip_comments(challenge))
    assert len(holes) == len(TARGETS)
    checked = list((ROOT / 'CorrelatedToB').glob('*.lean')) + [PAL / 'Solution.lean']
    forbidden = re.compile(r'\b(?:sorry|admit|axiom|unsafe)\b|\b(?:Lean\.ofReduceBool|Lean\.ofReduceNat)\b')
    for path in checked:
        assert not forbidden.search(strip_comments(path.read_text())), str(path)
    comparator = json.loads((PAL / 'comparator.json').read_text())
    names = ['CorrelatedToBChallenge.' + row['name'] for row in TARGETS]
    assert comparator['theorem_names'] == names
    meta = json.loads((PAL / 'formalization.yaml').read_text().split('\n', 1)[1])
    assert [s['lean'] for s in meta['alignment']['statements']] == names
    assert meta['status']['sorry_count'] == len(TARGETS)
    result = {'status':'passed', 'targets':len(TARGETS), 'definition_blocks_equal':True,
              'headers_equal':True, 'challenge_holes':len(holes), 'proof_admissions':0,
              'additional_source_axioms':0, 'lean_executed':False,
              'note':'Text checks only; no type checking, elaboration, kernel, Comparator or NanoDa run.'}
    print(json.dumps(result, indent=2))
    (ROOT / 'scripts' / 'source-audit.json').write_text(json.dumps(result, indent=2) + '\n')

if __name__ == '__main__':
    main()
