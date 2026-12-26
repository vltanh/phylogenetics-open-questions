#!/usr/bin/env python3
"""Validate Palomar v0.4 metadata against the bundled official schema snapshot."""
from pathlib import Path
import hashlib
import json
import yaml
import jsonschema

ROOT=Path(__file__).resolve().parents[1]

def main():
    schema_path=ROOT/'checks/formalization-v0.4.schema.json'
    metadata=ROOT/'lean/palomar/HoldoutCalibration/formalization.yaml'
    schema=json.loads(schema_path.read_text())
    document=yaml.safe_load(metadata.read_text())
    jsonschema.validate(document,schema)
    comparator=json.loads((metadata.parent/'comparator.json').read_text())
    mapped=[s['lean'] for s in document['alignment']['statements']]
    assert mapped==comparator['theorem_names']
    receipt={'schema_version':'v0.4','schema_valid':True,'mapped_targets':len(mapped),
             'schema_sha256':hashlib.sha256(schema_path.read_bytes()).hexdigest(),
             'lean_compiled':False}
    (ROOT/'checks/metadata-validation.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    print(json.dumps(receipt,indent=2,sort_keys=True))

if __name__=='__main__':main()
