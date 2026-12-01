#!/usr/bin/env python3
"""Reproducible standalone bundle and byte-level archive integrity check."""
from pathlib import Path
import argparse,hashlib,json,zipfile
ROOT=Path(__file__).resolve().parent.parent
OUT=ROOT/'submission';ARCHIVE=OUT/'chor2005.5-pattern-fptas-palomar.zip'
STAMP=(2026,11,29,0,0,0)

def source_files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and 'submission' not in p.relative_to(ROOT).parts
                  and '__pycache__' not in p.parts and '.lake' not in p.parts
                  and p.suffix not in {'.aux','.log','.out','.pyc','.olean','.ilean'})

def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def expected_manifest():
    return {'format':1,'question':'chor2005.5','lean_compiled':False,
            'files':{str(p.relative_to(ROOT)):digest(p) for p in source_files()}}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args();OUT.mkdir(exist_ok=True)
    expected=expected_manifest();manifest=OUT/'manifest.json'
    if args.check:
        assert json.loads(manifest.read_text())==expected,'manifest is stale'
        paths=source_files()+[manifest]
        with zipfile.ZipFile(ARCHIVE) as z:
            names={ROOT.name+'/'+str(p.relative_to(ROOT)) for p in paths}
            assert set(z.namelist())==names,'archive file set differs'
            for p in paths:
                assert z.read(ROOT.name+'/'+str(p.relative_to(ROOT)))==p.read_bytes(),p
        assert (OUT/'SHA256SUMS').read_text()==digest(ARCHIVE)+'  '+ARCHIVE.name+'\n'
        print(json.dumps({'status':'passed','archive_files':len(paths),'sha256':digest(ARCHIVE),'lean_compiled':False}))
        return
    manifest.write_text(json.dumps(expected,indent=2,sort_keys=True)+'\n')
    with zipfile.ZipFile(ARCHIVE,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in source_files()+[manifest]:
            info=zipfile.ZipInfo(ROOT.name+'/'+str(p.relative_to(ROOT)),STAMP)
            info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
            z.writestr(info,p.read_bytes())
    (OUT/'SHA256SUMS').write_text(digest(ARCHIVE)+'  '+ARCHIVE.name+'\n')
    print(json.dumps({'archive':str(ARCHIVE),'files':len(source_files())+1,'sha256':digest(ARCHIVE)}))
if __name__=='__main__':main()
