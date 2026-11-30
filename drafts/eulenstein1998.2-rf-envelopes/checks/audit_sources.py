#!/usr/bin/env python3
"""Source/package audit only. Does not invoke or simulate the Lean compiler."""
from pathlib import Path
import importlib.util
import json
import re
import subprocess
import sys
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT/'lean'
PALOMAR = LEAN/'palomar/RFEnvelopes'

def without_comments(text):
    out=[]
    i=depth=0
    while i<len(text):
        if text.startswith('/-',i):
            depth+=1;i+=2
        elif depth and text.startswith('-/',i):
            depth-=1;i+=2
        elif depth:
            i+=1
        elif text.startswith('--',i):
            i=text.find('\n',i)
            if i<0:break
        else:
            out.append(text[i]);i+=1
    assert depth==0
    return ''.join(out)

def main():
    subprocess.run([sys.executable,str(LEAN/'scripts/sync_challenge_defs.py'),'--check'],check=True)
    modules=sorted(LEAN.rglob('*.lean'))
    counts={}
    holes=0
    for p in modules:
        text=without_comments(p.read_text())
        rel=p.relative_to(ROOT).as_posix()
        bad=re.findall(r'\b(?:sorry|admit|axiom|unsafe)\b',text)
        if p.name=='Challenge.lean':
            assert bad==['sorry']*7,(rel,bad)
            holes=len(bad)
            imports=re.findall(r'^\s*import\s+(.*)$',text,re.M)
            assert imports==['Mathlib'],imports
        else:
            assert not bad,(rel,bad)
        counts[rel]=len(re.findall(r'^\s*(?:private\s+)?theorem\s+',text,re.M))
    config=json.loads((PALOMAR/'comparator.json').read_text())
    solution=(PALOMAR/'Solution.lean').read_text()
    targets=re.findall(r'-- BEGIN TARGET (\w+)',solution)
    assert config['theorem_names']==['RFEnvelopesChallenge.'+t for t in targets]
    assert len(targets)==7
    metadata=yaml.safe_load((PALOMAR/'formalization.yaml').read_text())
    schema=json.loads((PALOMAR/'formalization-v0.4.schema.json').read_text())
    jsonschema.Draft7Validator(schema).validate(metadata)
    assert 'axioms' not in metadata['status'], 'Do not claim extracted axioms before compiling'
    assert (LEAN/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    manifest=json.loads((LEAN/'lake-manifest.json').read_text())
    assert manifest['name']=='RFEnvelopes'
    mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert mathlib['inputRev']=='v4.37.0-rc1'
    for name in ('README.md','AUDIT.md','PAPER_LEAN_MAP.md','SUBMISSION.md',
                 'docs/paper.tex','docs/paper.pdf','checks/results.json'):
        assert (ROOT/name).is_file(),name
    results=json.loads((ROOT/'checks/results.json').read_text())
    assert results['status']=='PASS' and results['exhaustive_ordered_pairs']==11260
    report={'status':'PASS','lean_compiled':False,'comparator_run':False,
            'metadata_schema':'v0.4','proof_admission_tokens':0,
            'challenge_placeholders':holes,'exact_target_types':len(targets),
            'lean_theorem_declarations_by_file':counts,
            'mathlib_commit':mathlib['rev']}
    (ROOT/'checks/source-audit.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='lean_theorem_declarations_by_file'},sort_keys=True))

if __name__=='__main__':main()
