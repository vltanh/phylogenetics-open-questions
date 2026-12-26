#!/usr/bin/env python3
"""Deterministic full-source handoff archive and byte-for-byte payload audit."""
import pathlib,hashlib,tarfile,gzip,io
root=pathlib.Path(__file__).resolve().parents[1]
exclude={'submission.tar.gz','submission.sha256','PAYLOAD_SHA256SUMS.txt'}
files=sorted(p for p in root.rglob('*') if p.is_file() and p.name not in exclude
             and not {'.lake', '__pycache__'}.intersection(p.relative_to(root).parts)
             and p.suffix not in {'.aux','.log','.out','.pyc'})
manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(root).as_posix()+'\n' for p in files)
(root/'PAYLOAD_SHA256SUMS.txt').write_text(manifest)
files.append(root/'PAYLOAD_SHA256SUMS.txt')
raw=io.BytesIO()
with tarfile.open(fileobj=raw,mode='w',format=tarfile.PAX_FORMAT) as tar:
    for p in sorted(files):
        data=p.read_bytes(); info=tarfile.TarInfo(root.name+'/'+p.relative_to(root).as_posix())
        info.size=len(data); info.mtime=0; info.uid=info.gid=0; info.uname=info.gname=''; info.mode=0o644
        tar.addfile(info,io.BytesIO(data))
out=root/'submission.tar.gz'
with out.open('wb') as f:
    with gzip.GzipFile(fileobj=f,mode='wb',mtime=0,filename='') as z: z.write(raw.getvalue())
with tarfile.open(out,'r:gz') as tar:
    for p in files:
        name=root.name+'/'+p.relative_to(root).as_posix()
        assert tar.extractfile(name).read()==p.read_bytes(),name
sha=hashlib.sha256(out.read_bytes()).hexdigest()
(root/'submission.sha256').write_text(sha+'  submission.tar.gz\n')
print(f'{len(files)} source members byte-verified; archive SHA256 {sha}')
