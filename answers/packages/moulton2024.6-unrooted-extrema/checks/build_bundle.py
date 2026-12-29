"""Reproducible complete submission archive with a source manifest and an archive digest."""
from pathlib import Path
import argparse,gzip,hashlib,io,tarfile
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'submission/source.tar.gz'
MAN=ROOT/'submission/SHA256SUMS'

def source_files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
        and '__pycache__' not in p.parts and '.lake' not in p.parts
        and p not in (OUT,MAN) and p.suffix not in ('.pyc','.aux','.log','.out')
        and p.name!='ARCHIVE_SHA256')

def expected_manifest(files):
    return ''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in files)

def build(files,manifest):
    tarbytes=io.BytesIO()
    with tarfile.open(fileobj=tarbytes,mode='w',format=tarfile.PAX_FORMAT) as tar:
        entries=[(p.relative_to(ROOT).as_posix(),p.read_bytes()) for p in files]
        entries.append(('submission/SHA256SUMS',manifest.encode()))
        for name,data in sorted(entries):
            ti=tarfile.TarInfo(ROOT.name+'/'+name)
            ti.size=len(data);ti.mtime=0;ti.uid=ti.gid=0;ti.uname=ti.gname='';ti.mode=0o644
            tar.addfile(ti,io.BytesIO(data))
    out=io.BytesIO()
    with gzip.GzipFile(fileobj=out,mode='wb',filename='',mtime=0) as gz:
        gz.write(tarbytes.getvalue())
    return out.getvalue()

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
    files=source_files();manifest=expected_manifest(files);archive=build(files,manifest)
    assert (ROOT/'docs/paper.pdf').is_file(),'Missing final PDF'
    if args.check:
        assert MAN.read_text()==manifest,'Stale source manifest'
        assert (ROOT/'submission/ARCHIVE_SHA256').read_text() == hashlib.sha256(archive).hexdigest()+'  source.tar.gz\n'
        assert OUT.read_bytes()==archive,'Archive does not reproduce'
    else:
        MAN.write_text(manifest);OUT.write_bytes(archive)
        (ROOT/'submission/ARCHIVE_SHA256').write_text(hashlib.sha256(archive).hexdigest()+'  source.tar.gz\n')
    with tarfile.open(fileobj=io.BytesIO(archive),mode='r:gz') as tar:
        assert len(tar.getmembers())==len(files)+1
        for p in files:
            name=ROOT.name+'/'+p.relative_to(ROOT).as_posix()
            assert tar.extractfile(name).read()==p.read_bytes()
    print(f'{len(files)} source artifacts plus manifest; archive SHA-256 '+hashlib.sha256(archive).hexdigest())

if __name__=='__main__': main()
