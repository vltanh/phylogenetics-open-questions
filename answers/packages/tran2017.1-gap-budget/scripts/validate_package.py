#!/usr/bin/env python3
"""Check definitions, target replay, metadata and archive hashes."""
from pathlib import Path
import hashlib, json, subprocess, sys, zipfile
ROOT=Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_submission.py'),'--check'],check=True)
import yaml,jsonschema
manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
assert manifest['name']=='GapBudget'
assert next(x for x in manifest['packages'] if x['name']=='mathlib')['inputRev']=='v4.37.0-rc1'
schema=json.loads((ROOT/'scripts/schema/v0.4.schema.json').read_text())
metadata=yaml.safe_load((ROOT/'lean/palomar/GapBudget/formalization.yaml').read_text())
jsonschema.Draft7Validator(schema).validate(metadata)
assert set(json.loads((ROOT/'lean/palomar/GapBudget/comparator.json').read_text())['theorem_names']) == {
    st['lean'] for st in metadata['alignment']['statements']}
for line in (ROOT/'MANIFEST.sha256').read_text().splitlines():
    digest,name=line.split('  ',1)
    assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,name
archive=ROOT/'submission.zip'
assert hashlib.sha256(archive.read_bytes()).hexdigest()==(ROOT/'submission.zip.sha256').read_text().split()[0]
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    names=set(z.namelist())
    for line in (ROOT/'MANIFEST.sha256').read_text().splitlines():
        digest,name=line.split('  ',1)
        member=ROOT.name+'/'+name
        assert member in names
        assert hashlib.sha256(z.read(member)).hexdigest()==digest,member
print('v0.4 schema, exact source replay, archive integrity and manifest checks passed.')
