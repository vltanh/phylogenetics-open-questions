#!/usr/bin/env python3
"""Generate independent Palomar Challenge/Solution from canonical files.
Literal source replay only; never invokes a Lean compiler.
"""
from pathlib import Path
import re,json,argparse
ROOT=Path(__file__).resolve().parents[1]
MODULES=('Basic','Risk','Certificate','Concentration','Boundary')
NS='BHVConfidenceChallenge'
OUT=ROOT/'palomar/BHVConfidence'


def render():
    definitions=(ROOT/'BHVConfidence/Basic.lean').read_text()
    definitions=re.sub(r'^import .*$','',definitions,flags=re.M)
    definitions=definitions.replace('namespace BHVConfidence','namespace '+NS).replace('end BHVConfidence','end '+NS)
    challenge='/- GENERATED. Independent target skeleton; holes only here. -/\nimport Mathlib\n'+definitions+'\n'
    solution='/- GENERATED. Entire canonical source replay, independent of main library. -/\nimport Mathlib\n'
    targets=[]
    for name in MODULES:
        source=(ROOT/'BHVConfidence'/(name+'.lean')).read_text()
        source=re.sub(r'^import .*$','',source,flags=re.M)
        source=source.replace('namespace BHVConfidence','namespace '+NS).replace('end BHVConfidence','end '+NS)
        solution+='\n/- Canonical '+name+' source replay. -/\n'+source+'\n'
        if name=='Basic':continue
        heads=list(re.finditer(r'(?m)^theorem\s+(\w+)\b',source))
        assert heads, name
        challenge+='\nset_option autoImplicit false\nnamespace '+NS+'\n'
        for i,h in enumerate(heads):
            end=heads[i+1].start() if i+1<len(heads) else source.index('\nend '+NS,h.start())
            block=source[h.start():end]
            header,sep,body=block.partition(':= by')
            if not sep:raise ValueError('missing := by on '+h.group(1))
            target=NS+'.'+h.group(1)
            if target in targets:raise ValueError('duplicate theorem: '+target)
            targets.append(target)
            challenge+=header+':= by\n  sorry\n\n'
        challenge+='end '+NS+'\n'
    comp={'challenge_module':'BHVConfidence.Challenge',
          'solution_module':'BHVConfidence.Solution',
          'theorem_names':targets,'definition_names':[],
          'permitted_axioms':['propext','Quot.sound','Classical.choice'],
          'enable_nanoda':True}
    return {'Challenge.lean':challenge,'Solution.lean':solution,
            'comparator.json':json.dumps(comp,indent=2)+'\n'},targets


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');a=ap.parse_args()
    files,targets=render()
    for name,content in files.items():
        p=OUT/name
        if a.check:
            assert p.read_text()==content,'stale '+name
        else:p.write_text(content)
    for p in list((ROOT/'BHVConfidence').glob('*.lean'))+[OUT/'Solution.lean']:
        txt=p.read_text()
        txt=re.sub(r'/-.*?-/','',txt,flags=re.S)
        txt=re.sub(r'--.*','',txt)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',txt),(p,'unauthorized marker')
    challenge=(OUT/'Challenge.lean').read_text()
    assert len(re.findall(r'^  sorry$',challenge,re.M))==len(targets)
    assert len(targets)>15
    print(json.dumps({'targets':len(targets),'source_alignment':'PASS','compilation':'not run'}))

if __name__=='__main__':main()
