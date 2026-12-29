#!/usr/bin/env python3
from pathlib import Path
import argparse,re,json,subprocess,sys,yaml
P=Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(P/'lean/scripts/sync_challenge_defs.py'),'--check'],check=True)
for f in list((P/'lean/CladeHistories').glob('*.lean'))+[P/'lean/palomar/CladeHistories/Solution.lean']:
    text=f.read_text()
    # Drop comments before checking proof-bearing source.
    text=re.sub(r'/-[\s\S]*?-/','',text);text=re.sub(r'--[^\n]*','',text)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|ofReduceBool|unsafe)\b',text),f
cfg=json.loads((P/'lean/palomar/CladeHistories/comparator.json').read_text());assert len(cfg['theorem_names'])==30
manifest=json.loads((P/'lean/lake-manifest.json').read_text())
assert manifest['name']=='CladeHistories'
assert next(x for x in manifest['packages'] if x['name']=='mathlib')['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
meta=yaml.safe_load((P/'lean/palomar/CladeHistories/formalization.yaml').read_text())
assert [x['lean'] for x in meta['alignment']['statements']]==cfg['theorem_names']
parser=argparse.ArgumentParser(description='Static source audit; optional official metadata schema validation.')
parser.add_argument('--schema',type=Path,help='Path to official formalization.yaml v0.4 schema')
args=parser.parse_args()
schema=args.schema
if schema is not None:
    import jsonschema
    jsonschema.validate(meta,json.loads(schema.read_text()))
    print('Official v0.4 schema validation passed')
else:print('No --schema supplied: metadata schema validation not run')
receipt=P/'checks/kernel-verification.json'
if receipt.is_file():
    import hashlib
    record=json.loads(receipt.read_text())
    assert record['status']=='passed'
    for name,digest in record['source_sha256'].items():
        assert hashlib.sha256((P/name).read_bytes()).hexdigest()==digest,name
    print('Executed Lean and NanoDa verification receipt matches all Lean sources')
print('Static source/admission/pin and literal-header audit passed')
