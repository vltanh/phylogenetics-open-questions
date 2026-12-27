#!/usr/bin/env python3
"""Create and verify the reproducible source/paper/Palomar archive."""
import hashlib
import json
from pathlib import Path
import subprocess
import zipfile

root = Path(__file__).resolve().parents[1]
subprocess.run(['python3',str(root/'lean/scripts/sync_challenge.py'),'--check'],check=True)
assert (root/'docs/paper.pdf').is_file(), 'Build and review docs/paper.pdf first.'
ignored = {'.git','.lake','__pycache__'}
ignored_suffixes = {'.aux','.log','.out','.fls','.fdb_latexmk','.synctex.gz'}
files = sorted(p for p in root.rglob('*') if p.is_file()
    and not any(part in ignored for part in p.relative_to(root).parts)
    and p.name not in {'submission.zip','submission.sha256','archive-manifest.json'}
    and p.suffix not in ignored_suffixes)
manifest = {str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
manifest_path = root/'checks/archive-manifest.json'
manifest_path.write_text(json.dumps(manifest,indent=2)+'\n')
files.append(manifest_path)
archive = root/'submission.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in sorted(files):
        name=root.name+'/'+str(p.relative_to(root))
        info=zipfile.ZipInfo(name,date_time=(2026,11,29,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED
        info.external_attr=0o100644 << 16
        z.writestr(info,p.read_bytes())
with zipfile.ZipFile(archive) as z:
    for p in files:
        assert z.read(root.name+'/'+str(p.relative_to(root)))==p.read_bytes()
(root/'submission.sha256').write_text(hashlib.sha256(archive.read_bytes()).hexdigest()+'  submission.zip\n')
print(f'Archive verified byte-for-byte: {len(files)} files, {archive.stat().st_size} bytes.')
