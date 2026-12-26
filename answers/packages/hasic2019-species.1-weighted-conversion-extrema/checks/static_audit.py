#!/usr/bin/env python3
"""Source/package checks only: this script does not invoke Lean or Comparator."""
from pathlib import Path
import json
import re
import subprocess
import sys
import yaml
from jsonschema import Draft7Validator

ROOT=Path(__file__).resolve().parents[1]


def strip_comments(text):
    out=[];i=0;depth=0
    while i<len(text):
        if text[i:i+2]=='/-':depth+=1;i+=2
        elif depth and text[i:i+2]=='-/':depth-=1;i+=2
        elif depth:i+=1
        elif text[i:i+2]=='--':
            j=text.find('\n',i);i=len(text) if j<0 else j
        else:out.append(text[i]);i+=1
    assert depth==0,'unclosed Lean comment'
    return ''.join(out)


def main():
    subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_targets.py'),'--check'],check=True)
    proofs=list((ROOT/'lean/WeightedConversion').glob('*.lean'))
    solution=ROOT/'lean/palomar/WeightedConversion/Solution.lean'
    forbidden=[]
    for p in proofs+[solution]:
        hits=re.findall(r'\b(?:sorry|admit|axiom|unsafe)\b',strip_comments(p.read_text()))
        if hits:forbidden.append(str(p))
    assert not forbidden,forbidden
    pure_names=('Defs','ConeDefs','GeneralDefs','FrontierDefs','FrontierDPDefs')
    for name in pure_names:
        defs=(ROOT/'lean/WeightedConversion'/f'{name}.lean').read_text()
        assert not re.search(r'\b(?:theorem|lemma)\s',strip_comments(defs))
        local_imports=re.findall(r'^import WeightedConversion\.(\w+)$',defs,re.M)
        assert set(local_imports)<=set(pure_names),(name,local_imports)
    challenge=(ROOT/'lean/palomar/WeightedConversion/Challenge.lean').read_text()
    assert challenge.splitlines()[0]=='import WeightedConversion.FrontierDPDefs'
    assert len(re.findall(r'\bsorry\b',strip_comments(challenge)))==50
    cfg=json.loads((ROOT/'lean/palomar/WeightedConversion/comparator.json').read_text())
    assert len(cfg['theorem_names'])==50
    assert cfg['enable_nanoda'] is True
    metadata=yaml.safe_load((ROOT/'lean/palomar/WeightedConversion/formalization.yaml').read_text())
    schema=json.loads((ROOT/'lean/palomar/WeightedConversion/v0.4.schema.json').read_text())
    Draft7Validator(schema).validate(metadata)
    assert metadata['status']['sorry_count']==0
    assert set(metadata['status']['axioms']) == set(cfg['permitted_axioms'])
    assert [s['lean'] for s in metadata['alignment']['statements']]==cfg['theorem_names']
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert manifest['name']=='WeightedConversion'
    mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
    assert mathlib['inputRev']=='v4.37.0-rc1'
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    results=json.loads((ROOT/'checks/results.json').read_text())
    assert results['status']=='passed'
    cone_results=json.loads((ROOT/'checks/cone-results.json').read_text())
    assert cone_results['status']=='passed'
    frontier_results=json.loads((ROOT/'checks/frontier-results.json').read_text())
    assert frontier_results['status']=='passed'
    tex=(ROOT/'docs/paper.tex').read_text()
    assert len(re.findall(r'\\begin\{(?:theorem|lemma|corollary)\}',tex))==13
    # A PDF text check accompanies the separately recorded visual review.
    import pymupdf
    doc=pymupdf.open(ROOT/'docs/paper.pdf')
    assert len(doc)>0
    assert '??' not in ''.join(p.get_text() for p in doc)
    ntheorems=sum(len(re.findall(r'\btheorem\s+\w+',strip_comments(p.read_text()))) for p in proofs)
    record={'status':'passed','proof_source_modules':len(proofs),
            'proof_source_theorems':ntheorems,'palomar_targets':50,
            'metadata_schema':'official v0.4','paper_pages':len(doc),'numbered_paper_results':13,
            'proof_admissions':0,'definition_admissions':0,
            'challenge_intentional_holes':50,
            'script_invokes_lean':False,'script_invokes_comparator':False,
            'pdf_visual_review':'separate record in AUDIT.md'}
    print(json.dumps(record,indent=2))
    (ROOT/'checks/static-audit.json').write_text(json.dumps(record,indent=2)+'\n')

if __name__=='__main__':main()
