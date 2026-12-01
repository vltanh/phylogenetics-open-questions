"""Build a deterministic self-contained source archive and manifest.

Excludes ephemeral TeX build files, local render images and generated ZIP itself.
Run `python checks/build_package.py` to generate.
Run `python checks/build_package.py --check` to verify reproducibility (no writes).
"""
from pathlib import Path
import hashlib, zipfile, sys
ROOT=Path(__file__).resolve().parents[1]
DENY={'paper.log','paper.aux','paper.out','contact_sheet.png',
      'palomar-submission.zip','palomar-submission.sha256','MANIFEST.sha256'}

def collect():
    out=[]
    for p in ROOT.rglob('*'):
        if not p.is_file(): continue
        if p.name in DENY:continue
        if any(part.startswith('.') or part in ('__pycache__','rendered','.lake')
               for part in p.relative_to(ROOT).parts):continue
        if p.suffix in ('.pyc','.olean','.ilean'):continue
        out.append(p)
    return sorted(out, key=lambda p:p.relative_to(ROOT).as_posix())

def produce():
    from io import BytesIO
    paths=collect();manifest=''.join(
        f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n'
        for p in paths).encode()
    buff=BytesIO()
    with zipfile.ZipFile(buff,'w') as z:
        for p in paths:
            name=p.relative_to(ROOT).as_posix()
            info=zipfile.ZipInfo(name,(1980,1,1,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o100644 << 16
            z.writestr(info,p.read_bytes(),compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
        info=zipfile.ZipInfo('MANIFEST.sha256',(1980,1,1,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED
        info.external_attr=0o100644 << 16
        z.writestr(info,manifest,compresslevel=9)
    archive=buff.getvalue()
    sha=hashlib.sha256(archive).hexdigest()
    return paths,manifest,archive,(sha+'  palomar-submission.zip\n').encode()

if __name__=='__main__':
    paths,manifest,archive,checksum=produce()
    check='--check' in sys.argv
    files=[('MANIFEST.sha256',manifest),('palomar-submission.zip',archive),('palomar-submission.sha256',checksum)]
    if check:
        for p,bytes_ in files:
            assert (ROOT/p).read_bytes()==bytes_,f'mismatch: {p}'
        with zipfile.ZipFile(ROOT/'palomar-submission.zip') as z:
            assert z.testzip() is None
            assert len(z.namelist())==len(paths)+1
        print('Deterministic archive and manifest validated:',len(paths),'source files;',len(archive),'zip bytes')
    else:
        for p,bytes_ in files:(ROOT/p).write_bytes(bytes_)
        print('Created reproducible Palomar source bundle:',len(paths),'files;',len(archive),'zip bytes')
