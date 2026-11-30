"""Reproducible complete source/manuscript archive for review and Palomar."""
from pathlib import Path
import gzip,hashlib,io,json,tarfile
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'submission';OUT.mkdir(exist_ok=True)
excluded={'.lake','__pycache__','submission'}
files=[p for p in ROOT.rglob('*') if p.is_file() and not excluded.intersection(p.relative_to(ROOT).parts)
 and p.suffix not in {'.aux','.log','.out','.dvi','.pyc'}]
files.sort(key=lambda p:p.relative_to(ROOT).as_posix())
manifest={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
raw=io.BytesIO()
with tarfile.open(fileobj=raw,mode='w',format=tarfile.PAX_FORMAT) as tf:
 for p in files:
  data=p.read_bytes(); info=tarfile.TarInfo(ROOT.name+'/'+p.relative_to(ROOT).as_posix())
  info.size=len(data);info.mtime=0;info.mode=0o644;info.uid=info.gid=0
  tf.addfile(info,io.BytesIO(data))
archive=OUT/(ROOT.name+'.tar.gz')
with archive.open('wb') as f:
 with gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0) as gz:gz.write(raw.getvalue())
(OUT/'manifest.json').write_text(json.dumps({'project_path':ROOT.name+'/lean','files':manifest,
 'archive_sha256':hashlib.sha256(archive.read_bytes()).hexdigest()},indent=2)+'\n')
(OUT/'README.md').write_text('# Prepared submission\n\nExtract the archive and use `'+ROOT.name+'/lean` as the project path. '
'The independent Challenge, Solution, v0.4 metadata and Comparator configuration are under `palomar/SizeContraction`. '
'All sources and the paper are included. This is a prepared uncompiled proof draft; no external submission, '
'Comparator, NanoDa, or kernel verification has occurred.\n')
print(json.dumps({'archive':str(archive),'files':len(files),'sha256':hashlib.sha256(archive.read_bytes()).hexdigest()}))
