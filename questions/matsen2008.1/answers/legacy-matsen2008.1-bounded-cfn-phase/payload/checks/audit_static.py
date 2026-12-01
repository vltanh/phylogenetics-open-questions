#!/usr/bin/env python3
"""Source-only checks. This never invokes Lean and is not a kernel audit."""
from pathlib import Path
import argparse, hashlib, json, re
import make_targets

ROOT=Path(__file__).resolve().parents[1]

def uncomment(text):
    out=[];i=0;depth=0
    while i<len(text):
        if text.startswith('/-',i):depth+=1;i+=2
        elif depth and text.startswith('-/',i):depth-=1;i+=2
        elif depth:i+=1
        elif text.startswith('--',i):
            j=text.find('\n',i);i=len(text) if j<0 else j
        else:out.append(text[i]);i+=1
    if depth:raise ValueError('Unterminated Lean block comment')
    return ''.join(out)

def audit(schema=None):
    import yaml
    count=make_targets.generate(check=True)
    d=ROOT/'lean/palomar/BoundedCFN'
    challenge=uncomment((d/'Challenge.lean').read_text())
    defs=uncomment((ROOT/'lean/BoundedCFN/Defs.lean').read_text())
    assert re.findall(r'^import (.+)$',challenge,re.M)==['BoundedCFN.Defs']
    assert re.findall(r'^import (.+)$',defs,re.M)==['Mathlib']
    assert not re.search(r'^\s*(theorem|lemma|axiom)\b',defs,re.M)
    assert len(re.findall(r'\bsorry\b',challenge))==count
    proof_files=sorted((ROOT/'lean/BoundedCFN').glob('*.lean'))+[d/'Solution.lean']
    forbidden=r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b'
    for p in proof_files:
        assert not re.search(forbidden,uncomment(p.read_text())),str(p)
    cfg=json.loads((d/'comparator.json').read_text())
    meta=yaml.safe_load((d/'formalization.yaml').read_text())
    names=['BoundedCFNChallenge.'+n for n,_,_ in make_targets.TARGETS]
    assert cfg['theorem_names']==names
    assert [x['lean'] for x in meta['alignment']['statements']]==names
    assert meta['version']=='v0.4'
    assert meta['status']['sorry_count']==0
    assert cfg['enable_nanoda'] is True
    assert set(cfg['permitted_axioms'])=={'propext','Classical.choice','Quot.sound'}
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert manifest['name']=='BoundedCFN'
    mathlib=next(x for x in manifest['packages'] if x['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    result={'status':'passed','type':'static source review, not Lean verification',
      'selected_targets':count,'paper_numbered_results':7,'proof_files_scanned':len(proof_files),
      'proof_library_and_solution_admissions':0,'intentional_challenge_holes':count,
      'definition_theorem_count':0,'signatures_synchronized':True,
      'mathlib_revision':mathlib['rev'],'schema_validation':'not run',
      'lean_elaboration_compilation_kernel_audit':'not run',
      'comparator_nanoda':'not run'}
    if schema:
        import jsonschema
        schema=Path(schema);raw=schema.read_bytes()
        expected=json.loads((ROOT/'checks/schema-source.json').read_text())
        digest=hashlib.sha256(raw).hexdigest()
        assert digest==expected['sha256'],'Unexpected official schema revision; review and update provenance explicitly.'
        jsonschema.Draft7Validator(json.loads(raw)).validate(meta)
        result['schema_validation']='passed official v0.4'
        result['schema_sha256']=digest
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--schema');p.add_argument('--record',action='store_true')
    a=p.parse_args();result=audit(a.schema)
    if a.record:(ROOT/'checks/static-verification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
