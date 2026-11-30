#!/usr/bin/env python3
"""Create a deterministic source/PDF archive; no proof verification or submission."""
from pathlib import Path
import gzip,hashlib,io,tarfile
root=Path(__file__).resolve().parents[1]
out=root/'submission';out.mkdir(exist_ok=True)
excluded={'submission','__pycache__','.lake'}
suffixes={'.aux','.log','.out','.fls','.fdb_latexmk','.pyc'}
files=sorted(p for p in root.rglob('*') if p.is_file()
             and not excluded.intersection(p.relative_to(root).parts)
             and p.suffix not in suffixes)
manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(root).as_posix()+'\n' for p in files)
(out/'MANIFEST.sha256').write_text(manifest)
buffer=io.BytesIO()
with tarfile.open(fileobj=buffer,mode='w',format=tarfile.PAX_FORMAT) as tar:
    for path in files+[out/'MANIFEST.sha256']:
        data=path.read_bytes()
        info=tarfile.TarInfo(root.name+'/'+path.relative_to(root).as_posix())
        info.size=len(data);info.mode=0o644;info.mtime=0
        tar.addfile(info,io.BytesIO(data))
archive=out/'palomar-submission.tar.gz'
with archive.open('wb') as raw:
    with gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,filename='') as zipped:
        zipped.write(buffer.getvalue())
sha=hashlib.sha256(archive.read_bytes()).hexdigest()
(out/'SHA256SUMS').write_text(sha+'  '+archive.name+'\n')
print(f'{len(files)} files; archive SHA256 {sha}')
