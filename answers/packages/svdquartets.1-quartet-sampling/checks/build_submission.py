#!/usr/bin/env python3
"""Build a deterministic standalone Palomar source archive, including Apache-2.0."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import json
import os

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT/'submission.zip'
MANIFEST = ROOT/'checks'/'submission-manifest.json'
SUFFIXES = {'.lean','.toml','.json','.yaml','.md','.tex','.pdf','.py','.txt'}
STAMP = (2026,11,29,0,0,0)


def main():
    files = {}
    for parent, dirs, names in os.walk(ROOT):
        dirs[:] = sorted(d for d in dirs if d not in {'.lake','__pycache__','.git'})
        for name in sorted(names):
            path = Path(parent)/name
            if path == MANIFEST or path == OUTPUT:
                continue
            if path.suffix in SUFFIXES or name in {'lean-toolchain','.gitignore','LICENSE'}:
                files[path.relative_to(ROOT).as_posix()] = path.read_bytes()
    license_path = ROOT/'LICENSE'
    if not license_path.exists():
        license_path = ROOT.parent/'LICENSE'
    if not license_path.is_file():
        license_path = ROOT.parent.parent/'docs'/'LICENSE'
    files['LICENSE'] = license_path.read_bytes()
    required = {'README.md','LICENSE','docs/paper.pdf','docs/paper.tex',
                'lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain',
                'lean/palomar/QuartetSampling/Challenge.lean',
                'lean/palomar/QuartetSampling/Solution.lean',
                'lean/palomar/QuartetSampling/comparator.json',
                'lean/palomar/QuartetSampling/formalization.yaml',
                'lean/scripts/Audit.lean','lean/scripts/check_challenge.py','checks/verify.py'}
    assert required <= files.keys(), required-files.keys()
    manifest = {'format':'standalone Palomar source package',
                'files':{name:sha256(data).hexdigest() for name,data in sorted(files.items())},
                'note':'Verification status is stated in README.md and metadata; this manifest records bytes, not proof validity.'}
    data=(json.dumps(manifest,indent=2,ensure_ascii=False)+'\n').encode()
    MANIFEST.write_bytes(data)
    files['checks/submission-manifest.json']=data
    with ZipFile(OUTPUT,'w',compression=ZIP_DEFLATED,compresslevel=9) as z:
        for name,data in sorted(files.items()):
            info=ZipInfo(name,STAMP)
            info.compress_type=ZIP_DEFLATED
            info.external_attr=0o100644 << 16
            z.writestr(info,data)
    with ZipFile(OUTPUT) as z:
        assert z.testzip() is None
        assert required <= set(z.namelist())
    print(json.dumps({'archive':'submission.zip','files':len(files),
                      'bytes':OUTPUT.stat().st_size,'sha256':sha256(OUTPUT.read_bytes()).hexdigest()}))


if __name__ == '__main__':
    main()
