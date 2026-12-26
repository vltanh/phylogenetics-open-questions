#!/usr/bin/env python3
"""Generate/check the independent challenge and matching solution statement types."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
MODULES = ['Defs','SecondMoment','Risk','Sampling','Hierarchy','Main']
TARGETS = [
    ('Hierarchy','gadget_binary_hierarchy','hk cfg'),
    ('Main','all_quartets_injective','hk'),
    ('Main','quartet_sampling_lower_bound','hk dec hd'),
    ('Main','fixed_target_lower_bound','hk dec hd'),
    ('Main','necessary_quartet_budget','hk δ hδ dec hd hsuccess'),
    ('Budget','necessary_logarithmic_budget','hk δ hδ0 hδ dec hd hsuccess'),
]

def definitions():
    out=[]
    for module in MODULES:
        lines=(ROOT/'QuartetSampling'/f'{module}.lean').read_text().splitlines()
        i=0
        while i<len(lines):
            if re.match(r'^(?:noncomputable )?(?:def|abbrev) ',lines[i]):
                start=i
                while i<len(lines) and lines[i].strip():
                    i+=1
                out.append('\n'.join(lines[start:i]))
            i+=1
    return '\n\n'.join(out)

def statement(module,name):
    text=(ROOT/'QuartetSampling'/f'{module}.lean').read_text()
    found=re.search(r'^theorem '+re.escape(name)+r'\b[\s\S]*? := by',text,re.M)
    assert found, name
    return found.group()

def render():
    challenge=('import Mathlib\n\n-- Independent definitions, copied mechanically from the library.\n'
               'namespace QuartetSampling\nopen Finset\n\n'+definitions()+'\n\nend QuartetSampling\n\n'
               'namespace QuartetSamplingChallenge\nopen QuartetSampling\n\n')
    solution=('import QuartetSampling.Budget\n\nnamespace QuartetSamplingChallenge\nopen QuartetSampling\n\n')
    for module,name,args in TARGETS:
        sig=statement(module,name)
        challenge+=sig+'\n  sorry\n\n'
        solution+=sig+'\n  exact QuartetSampling.'+name+' '+args+'\n\n'
    challenge+='end QuartetSamplingChallenge\n'
    solution+='end QuartetSamplingChallenge\n'
    return {'Challenge.lean':challenge,'Solution.lean':solution}

for filename,expected in render().items():
    path=ROOT/'palomar'/'QuartetSampling'/filename
    if '--write' in sys.argv:
        path.write_text(expected)
    else:
        assert path.read_text()==expected, f'{filename} differs from mechanically copied definitions/types'
print('Challenge definitions and six theorem types match the library and solution.')
