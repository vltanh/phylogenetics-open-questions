"""Generate/check independent Challenge and exact Solution theorem interfaces."""

import argparse
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1]
TARGETS = json.loads((LEAN/'scripts/targets.json').read_text())
BEGIN = '-- BEGIN SHARED DEFINITIONS'
END = '-- END SHARED DEFINITIONS'


def strip_comments(text):
    text = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)


def header(text, name):
    start = re.search(r'^theorem '+re.escape(name)+r'\b', text, flags=re.M)
    if not start:
        raise ValueError(f'Missing theorem {name}')
    return text[start.start():].split(':=',1)[0].rstrip()


def outputs():
    defs=(LEAN/'RootingSamples/Defs.lean').read_text()
    shared=defs.split(BEGIN,1)[1].split(END,1)[0]
    sources='\n'.join(p.read_text() for p in sorted((LEAN/'RootingSamples').glob('*.lean')))
    prefix='open scoped BigOperators\nopen RootingSamples\n\nnamespace RootingSamplesChallenge\n\nvariable {α β : Type*} [Fintype α] [Fintype β]\n\n'
    challenge='import Mathlib\n\nopen scoped BigOperators\nnamespace RootingSamples\n'+BEGIN+shared+END+'\nend RootingSamples\n\n'+prefix
    solution='import RootingSamples.ExtensionMain\n\n'+prefix
    for name,args in TARGETS.items():
        statement=header(sources,name)
        challenge+=statement+' := by\n  sorry\n\n'
        solution+=statement+' := by\n  exact RootingSamples.'+name+' '+args+'\n\n'
    challenge+='end RootingSamplesChallenge\n'
    solution+='end RootingSamplesChallenge\n'
    audit='import RootingSamples.ExtensionMain\n\n'+''.join('#print axioms RootingSamples.'+n+'\n' for n in TARGETS)
    comparator={'challenge_module':'RootingSamples.Challenge',
                'solution_module':'RootingSamples.Solution',
                'theorem_names':['RootingSamplesChallenge.'+n for n in TARGETS],
                'definition_names':[],
                'permitted_axioms':['propext','Quot.sound','Classical.choice'],
                'enable_nanoda':True}
    out={LEAN/'palomar/RootingSamples/Challenge.lean':challenge,
         LEAN/'palomar/RootingSamples/Solution.lean':solution,
         LEAN/'palomar/RootingSamples/comparator.json':json.dumps(comparator,indent=2)+'\n',
         LEAN/'scripts/Audit.lean':audit}
    return out


def main(check):
    for path,text in outputs().items():
        if check:
            assert path.read_text()==text, f'Out of sync: {path}'
        else:
            path.write_text(text)
    for path in (LEAN/'RootingSamples').glob('*.lean'):
        clean=strip_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',clean),path
    solution=strip_comments((LEAN/'palomar/RootingSamples/Solution.lean').read_text())
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',solution)
    print(f'{len(TARGETS)} theorem interfaces match; shared definitions match; no source admissions.')
    print('This is a source check. Lean, Comparator and NanoDa were not executed.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    main(parser.parse_args().check)
