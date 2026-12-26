#!/usr/bin/env python3
"""Reproducibly package the final source and PDF; --check never modifies files."""
from pathlib import Path
import argparse, hashlib, json, zipfile
ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {'submission.zip', 'submission-manifest.json', 'submission.sha256'}
SUFFIXES = {'.aux','.log','.out','.pyc','.synctex.gz'}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def source_files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
       and p.name not in EXCLUDED and p.suffix not in SUFFIXES
       and not any(x in {'.git','.lake','__pycache__'} for x in p.relative_to(ROOT).parts))

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    files=source_files()
    manifest={'format':1,'question':'steel2012.1','research_status':'Partial',
      'lean_status':'source-reviewed uncompiled draft',
      'manifest_excludes':'This manifest and the archive/checksum themselves.',
      'files':[{'path':p.relative_to(ROOT).as_posix(),'bytes':p.stat().st_size,
                'sha256':digest(p.read_bytes())} for p in files]}
    manifest_data=(json.dumps(manifest,indent=2)+'\n').encode()
    mp=ROOT/'submission-manifest.json';zp=ROOT/'submission.zip';sp=ROOT/'submission.sha256'
    if not args.check:
        mp.write_bytes(manifest_data)
        with zipfile.ZipFile(zp,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as archive:
            for p in files+[mp]:
                name=ROOT.name+'/'+p.relative_to(ROOT).as_posix()
                zi=zipfile.ZipInfo(name,date_time=(2026,11,29,0,0,0))
                zi.create_system=3;zi.external_attr=0o100644<<16
                zi.compress_type=zipfile.ZIP_DEFLATED
                archive.writestr(zi,p.read_bytes(),compresslevel=9)
        sp.write_text(digest(zp.read_bytes())+'  submission.zip\n')
    assert mp.read_bytes()==manifest_data, 'Manifest differs from current files'
    expected={ROOT.name+'/'+p.relative_to(ROOT).as_posix():p.read_bytes() for p in files+[mp]}
    with zipfile.ZipFile(zp) as archive:
        assert len(archive.namelist())==len(expected)
        assert set(archive.namelist())==set(expected)
        for name,data in expected.items():assert archive.read(name)==data,name
    assert sp.read_text()==digest(zp.read_bytes())+'  submission.zip\n'
    print(json.dumps({'archive_check':'PASS','source_files':len(files),
      'archive_entries':len(expected),'archive_bytes':zp.stat().st_size,
      'sha256':digest(zp.read_bytes()),'lean_compilation':'NOT RUN'}))

if __name__=='__main__':main()
