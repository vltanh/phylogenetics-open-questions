"""Build a deterministic full-source Palomar review archive (no Lean invocation)."""
from pathlib import Path
from hashlib import sha256
import zipfile
ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={'submission.zip','submission.zip.sha256','MANIFEST.sha256'}
BAD_SUFFIXES={'.aux','.log','.out','.fdb_latexmk','.fls','.pyc'}

def payload():
    out=[]
    for f in sorted(ROOT.rglob('*')):
        if not f.is_file() or f.name in EXCLUDE or f.suffix in BAD_SUFFIXES:continue
        rel=f.relative_to(ROOT)
        if any(t in {'__pycache__','.git','_renders','.lake'} for t in rel.parts):continue
        if f.name.startswith('_'):continue
        out.append((str(rel),f.read_bytes()))
    return out

def build():
    files=payload()
    manifest=''.join(sha256(blob).hexdigest()+'  '+name+'\n' for name,blob in files).encode()
    files.append(('MANIFEST.sha256',manifest))
    with zipfile.ZipFile(ROOT/'submission.zip','w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name,blob in sorted(files):
            entry=zipfile.ZipInfo(ROOT.name+'/'+name,(2026,11,30,0,0,0))
            entry.compress_type=zipfile.ZIP_DEFLATED
            entry.external_attr=(0o100644<<16)
            z.writestr(entry,blob,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    (ROOT/'MANIFEST.sha256').write_bytes(manifest)
    (ROOT/'submission.zip.sha256').write_text(sha256((ROOT/'submission.zip').read_bytes()).hexdigest()+'  submission.zip\n')
    return len(files),sha256((ROOT/'submission.zip').read_bytes()).hexdigest()

if __name__=='__main__':print(*build())
