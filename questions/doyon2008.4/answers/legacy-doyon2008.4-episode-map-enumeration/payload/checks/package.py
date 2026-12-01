#!/usr/bin/env python3
"""Create an immutable source archive and SHA-256 manifests."""
import hashlib
from pathlib import Path
import zipfile

root=Path(__file__).resolve().parents[1]
excluded={'palomar-submission.zip','submission.sha256','manifest.sha256'}
files=sorted(p for p in root.rglob('*') if p.is_file()
             and p.name not in excluded
             and not any(x in p.parts for x in ['.lake','__pycache__'])
             and not (p.parent.name=='docs' and p.suffix in
                      ['.aux','.log','.out','.toc','.fls','.fdb_latexmk']))
manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(root))+'\n' for p in files)
(root/'manifest.sha256').write_text(manifest)
files.append(root/'manifest.sha256')
archive=root/'palomar-submission.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in sorted(files):
        item=zipfile.ZipInfo(str(Path(root.name)/p.relative_to(root)),date_time=(2026,11,29,0,0,0))
        item.compress_type=zipfile.ZIP_DEFLATED
        item.external_attr=0o100644 << 16
        z.writestr(item,p.read_bytes())
(root/'submission.sha256').write_text(hashlib.sha256(archive.read_bytes()).hexdigest()+'  '+archive.name+'\n')
print(f'{len(files)} files packaged; {archive.stat().st_size} bytes')
