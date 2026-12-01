#!/usr/bin/env python3
"""Read-only manifest/ZIP byte audit; does not invoke Lean or change the package."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
manifest = ROOT/'MANIFEST.sha256'
entries = {}
for line in manifest.read_text().splitlines():
    digest, rel = line.split('  ', 1)
    assert rel not in entries
    data = (ROOT/rel).read_bytes()
    assert hashlib.sha256(data).hexdigest() == digest, rel
    entries[rel] = data
entries['MANIFEST.sha256'] = manifest.read_bytes()
archive = ROOT/'submission.zip'
with zipfile.ZipFile(archive) as z:
    expected = {ROOT.name+'/'+name for name in entries}
    assert set(z.namelist()) == expected
    assert len(z.namelist()) == len(expected)
    for name, data in entries.items():
        assert z.read(ROOT.name+'/'+name) == data, name
all_files = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*') if p.is_file()}
assert all_files == set(entries) | {'submission.zip'}, sorted(all_files-set(entries)-{'submission.zip'})
print(json.dumps({
    'status':'passed',
    'manifest_files':len(entries)-1,
    'zip_files':len(entries),
    'directory_files':len(all_files),
    'archive_bytes':archive.stat().st_size,
    'archive_sha256':hashlib.sha256(archive.read_bytes()).hexdigest(),
    'lean_compiled':False,
},indent=2))
