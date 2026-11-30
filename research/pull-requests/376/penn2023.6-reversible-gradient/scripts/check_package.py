#!/usr/bin/env python3
"""Static source, schema and pin checks. Does not invoke Lean."""
from pathlib import Path
import hashlib, importlib.util, json, re
import jsonschema, yaml

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT / 'lean/palomar/ReversibleGradME'
spec = importlib.util.spec_from_file_location('sync_palomar', ROOT/'lean/scripts/sync_palomar.py')
sync = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync)
outputs, audit, names = sync.expected()
for name, data in outputs.items():
    assert (PAL/name).read_text() == data, ('Generated source drift', name)
assert (ROOT/'lean/scripts/Audit.lean').read_text() == audit

# Erase nested block comments and line comments before checking proof tokens.
def lean_code(text):
    out=[]; depth=0; i=0
    while i < len(text):
        if text[i:i+2]=='/-':
            depth+=1; i+=2
        elif depth and text[i:i+2]=='-/':
            depth-=1; i+=2
        elif depth:
            i+=1
        elif text[i:i+2]=='--':
            i=text.find('\n',i)
            if i<0:break
        else:
            out.append(text[i]); i+=1
    assert depth==0, 'Unclosed Lean block comment'
    return ''.join(out)

sources=sorted((ROOT/'lean/ReversibleGradME').glob('*.lean'))+[PAL/'Solution.lean']
for path in sources:
    code=lean_code(path.read_text())
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',code), path
    if path.name=='Solution.lean':
        assert re.findall(r'^import (.*)$',code,re.M)==['Mathlib']
challenge=lean_code((PAL/'Challenge.lean').read_text())
assert len(re.findall(r'\bsorry\b',challenge))==len(names)
assert not re.search(r'^import .*Solution',challenge,re.M)

defs=sync.body((ROOT/'lean/ReversibleGradME/Defs.lean').read_text())
assert defs in (PAL/'Challenge.lean').read_text()
assert defs in (PAL/'Solution.lean').read_text()
cs=sync.declarations((PAL/'Challenge.lean').read_text())
ss=sync.declarations((PAL/'Solution.lean').read_text())
assert cs==ss
assert [sync.NS+'.'+n for n,_ in cs]==names

metadata=yaml.safe_load((PAL/'formalization.yaml').read_text())
schema=json.loads((ROOT/'lean/palomar/formalization-v0.4.schema.json').read_text())
jsonschema.Draft7Validator(schema).validate(metadata)
assert [x['lean'] for x in metadata['alignment']['statements']]==names
assert metadata['status']['sorry_count']==0
assert metadata['status']['formal_status']=='source-reviewed; uncompiled'
manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
assert manifest['name']=='ReversibleGradME'
mathlib=next(x for x in manifest['packages'] if x['name']=='mathlib')
assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'

receipt={'public_theorems':len(names),'proof_source_files_checked':len(sources),
         'implementation_proof_holes':0,'new_axiom_declarations':0,
         'intentional_challenge_holes':len(names),'canonical_definitions':'identical',
         'challenge_solution_signatures':'identical','standalone_solution':'exact source replay',
         'metadata_schema':'v0.4 valid','manifest_project_name':'ReversibleGradME',
         'mathlib_revision':mathlib['rev'],'lean_toolchain':'leanprover/lean4:v4.37.0-rc1',
         'lean_executed':False,'comparator_executed':False,'nanoda_executed':False,
         'source_sha256':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in sources}}
(ROOT/'checks/static_receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k!='source_sha256'},sort_keys=True))
