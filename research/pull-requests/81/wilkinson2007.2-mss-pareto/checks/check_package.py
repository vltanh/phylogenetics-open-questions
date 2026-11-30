#!/usr/bin/env python3
"""Validate metadata and reproducible archive; no Lean compilation."""
from pathlib import Path
import hashlib
import json
import zipfile
import yaml
import jsonschema
from build_submission import ROOT, payload


def main():
    metadata = yaml.safe_load((ROOT/'lean/palomar/MSSPareto/formalization.yaml').read_text())
    schema = json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata, schema)
    paths = payload()
    expected = ''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+
                       p.relative_to(ROOT).as_posix()+'\n' for p in paths)
    manifest = ROOT/'submission/SHA256SUMS'
    assert manifest.read_text() == expected, 'Payload changed; rebuild submission.'
    with zipfile.ZipFile(ROOT/'submission/palomar-submission.zip') as z:
        expected_paths = {ROOT.name+'/'+p.relative_to(ROOT).as_posix() for p in paths+[manifest]}
        assert set(z.namelist()) == expected_paths
        assert z.testzip() is None
        for p in paths+[manifest]:
            assert z.read(ROOT.name+'/'+p.relative_to(ROOT).as_posix()) == p.read_bytes()
    print(json.dumps({'metadata_schema':'v0.4','metadata_valid':True,
                      'payload_files':len(paths),'archive_integrity':True,
                      'lean_compilation_performed':False},indent=2))


if __name__ == '__main__':
    main()
