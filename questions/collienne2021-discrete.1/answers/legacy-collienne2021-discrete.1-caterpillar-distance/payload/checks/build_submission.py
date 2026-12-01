#!/usr/bin/env python3
"""Build or verify a deterministic standalone submission archive."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / 'palomar-submission.zip'
MANIFEST = ROOT / 'submission-manifest.json'
DIGEST = ROOT / 'palomar-submission.sha256'
EXCLUDED = {ARCHIVE.name, MANIFEST.name, DIGEST.name}

def payload():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
        and p.name not in EXCLUDED
        and not any(x in {'.lake','__pycache__','.git'} for x in p.relative_to(ROOT).parts)
        and p.suffix not in {'.aux','.log','.out','.pyc','.gz'})

def expected():
    return {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in payload()}

def verify():
    manifest = json.loads(MANIFEST.read_text())
    assert manifest == expected(), 'Source files changed since packaging'
    assert DIGEST.read_text().split()[0] == sha256(ARCHIVE.read_bytes()).hexdigest()
    with zipfile.ZipFile(ARCHIVE) as z:
        for rel, digest in manifest.items():
            assert sha256(z.read(ROOT.name+'/'+rel)).hexdigest() == digest
        assert json.loads(z.read(ROOT.name+'/'+MANIFEST.name)) == manifest
        assert set(z.namelist()) == {ROOT.name+'/'+r for r in manifest} | {ROOT.name+'/'+MANIFEST.name}
    print(f'Archive integrity and {len(manifest)} source hashes verified')

def build():
    manifest = expected()
    MANIFEST.write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    with zipfile.ZipFile(ARCHIVE,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in payload()+[MANIFEST]:
            item = zipfile.ZipInfo(ROOT.name+'/'+str(p.relative_to(ROOT)),(2026,11,29,0,0,0))
            item.compress_type = zipfile.ZIP_DEFLATED
            item.external_attr = 0o644 << 16
            z.writestr(item,p.read_bytes())
    DIGEST.write_text(sha256(ARCHIVE.read_bytes()).hexdigest()+'  '+ARCHIVE.name+'\n')
    verify()

if __name__ == '__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true')
    if parser.parse_args().check:verify()
    else:build()
