#!/usr/bin/env python3
"""Deterministically generate/check independent Challenge and standalone replay."""
from pathlib import Path
import json,re,sys
ROOT=Path(__file__).resolve().parents[1]
MODULES=['Algebra','Certificates','Bounds','Degeneracy','Reduction','Fixture','GlobalCertificate','PolyhedralSemantics','Nonattainment']
EXCLUDE={'linear_split','positive_normalization','negative_normalization','mean_const','scatter_const','dot3_scaled','dot3_sub','mean_scaled','scatter_scaled','exists_normalization','interior_endpoint_improvement'}

def body(s):
    return s.split('namespace SegmentLDA\n',1)[1].rsplit('end SegmentLDA',1)[0].strip()

def collect():
    declarations=[]; proofs=[]
    for name in MODULES:
        s=(ROOT/'SegmentLDA'/f'{name}.lean').read_text()
        b=body(s); proofs.append(b)
        for match in re.finditer(r'(?m)^[ \t]*theorem (\w+)',b):
            target=match.group(1)
            start=match.start(); end=b.index(':= by',start)
            if target not in EXCLUDE:
                declarations.append((target,b[start:end].strip(),name))
    return declarations,proofs

def outputs():
    defs=(ROOT/'SegmentLDA'/'Defs.lean').read_text()
    prefix='import Mathlib\n\nnoncomputable section\nnamespace SegmentLDAChallenge\n'+body(defs)+'\n\n'
    decls,proofs=collect()
    challenge=prefix+'\n\n'.join(s+' := by\n  sorry' for _,s,_ in decls)+'\n\nend SegmentLDAChallenge\n'
    solution=prefix+'\n\n'.join(proofs)+'\n\nend SegmentLDAChallenge\n'
    config={'challenge_module':'SegmentLDA.Challenge','solution_module':'SegmentLDA.Solution',
        'theorem_names':['SegmentLDAChallenge.'+t for t,_,_ in decls],
        'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],
        'enable_nanoda':True}
    audit='import SegmentLDA\n\n'+'\n'.join('#print axioms SegmentLDA.'+t for t,_,_ in decls)+'\n'
    result={ROOT/'palomar/SegmentLDA/Challenge.lean':challenge,
        ROOT/'palomar/SegmentLDA/Solution.lean':solution,
        ROOT/'palomar/SegmentLDA/comparator.json':json.dumps(config,indent=2)+'\n',
        ROOT/'scripts/Audit.lean':audit,
        ROOT/'scripts/targets.json':json.dumps([{'name':t,'module':m} for t,_,m in decls],indent=2)+'\n'}
    return result

if __name__=='__main__':
    check='--check' in sys.argv
    for p,s in outputs().items():
        if check:
            if not p.exists() or p.read_text()!=s: raise SystemExit('out of sync: '+str(p))
        else: p.write_text(s)
    for name in ['Defs']+MODULES:
        s=(ROOT/'SegmentLDA'/f'{name}.lean').read_text()
        # Comments are stripped before checking proof-hole or axiom tokens.
        s=re.sub(r'/\-.*?\-/','',s,flags=re.S)
        s=re.sub(r'--[^\n]*','',s)
        if re.search(r'\b(sorry|admit|axiom|opaque)\b',s): raise SystemExit('forbidden declaration/proof token: '+name)
    print(json.dumps({'mode':'check' if check else 'generate','targets':len(collect()[0]),'definitions':'identical','solution':'standalone full replay','Lean':'uncompiled'},indent=2))
