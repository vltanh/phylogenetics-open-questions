"""Generate or check literal standalone Challenge and Solution.
This is source replay, not Lean elaboration or kernel verification.
"""
from pathlib import Path
import re,json,sys
ROOT=Path(__file__).resolve().parents[1]
MODS=['Basic','Spider','Geometry','Robust','Recognition','Pages']
NS='ConsensusCliquesChallenge'


def render():
    sol='import Mathlib\n\n/- Generated independent replay; Lean uncompiled. -/\n'
    chal='import Mathlib\n\n/- Generated independent targets; `sorry` is intentional here only. -/\n'
    target_names=[]
    for name in MODS:
        raw=(ROOT/'ConsensusCliques'/(name+'.lean')).read_text()
        raw=re.sub(r'^import .*$','',raw,flags=re.M)
        raw=re.sub(r'\bnamespace ConsensusCliques\b','namespace '+NS,raw)
        raw=re.sub(r'\bend ConsensusCliques\b','end '+NS,raw)
        sol+='\n\n/- Module '+name+'. -/\n'+raw
        pattern=re.compile(r'^(?:theorem |def |noncomputable def |abbrev |structure |end )',re.M)
        positions=list(pattern.finditer(raw)); repl=[]
        for i,m in enumerate(positions):
            if not raw[m.start():].startswith('theorem '):continue
            end=positions[i+1].start() if i+1<len(positions) else len(raw)
            block=raw[m.start():end]
            header,sep,body=block.partition(':= by')
            if not sep: raise ValueError('missing proof by: '+name+': '+block[:100])
            theorem=re.match(r'theorem\s+(\S+)',header).group(1)
            target_names.append(NS+'.'+theorem)
            repl.append((m.start(),end,header+':= by\n  sorry\n\n'))
        for a,b,v in reversed(repl):raw=raw[:a]+v+raw[b:]
        chal+='\n\n/- Module '+name+'. -/\n'+raw
    comp={'challenge_module':'ConsensusCliques.Challenge',
          'solution_module':'ConsensusCliques.Solution',
          'theorem_names':target_names,'definition_names':[],
          'permitted_axioms':['propext','Quot.sound','Classical.choice'],
          'enable_nanoda':True}
    files={'Challenge.lean':chal,'Solution.lean':sol,
           'comparator.json':json.dumps(comp,indent=2)+'\n'}
    return files,target_names


def main():
    files,targets=render(); check='--check' in sys.argv
    for name,s in files.items():
        p=ROOT/'palomar/ConsensusCliques'/name
        if check:
            assert p.read_text()==s,(name,'out of sync')
        else:p.write_text(s)
    for p in list((ROOT/'ConsensusCliques').glob('*.lean'))+[ROOT/'palomar/ConsensusCliques/Solution.lean']:
        s=re.sub(r'/-.*?-/','',p.read_text(),flags=re.S)
        s=re.sub(r'--.*','',s)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s),(p,'unsound source marker')
    assert len(targets)==len(set(targets))
    print(json.dumps({'targets':len(targets),'status':'literal source replay PASS','lean_compiled':False}))

if __name__=='__main__':main()
