#!/usr/bin/env python3
"""Create a deterministic, self-contained source submission archive."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {'submission.zip', 'submission-manifest.json'}
TEMP_SUFFIXES = {'.aux', '.log', '.out', '.fdb_latexmk', '.fls', '.pyc', '.synctex.gz'}

def source_files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and p.relative_to(ROOT).as_posix() not in EXCLUDED
                  and not any(x in {'.lake', '__pycache__', '.git'} for x in p.parts)
                  and p.suffix not in TEMP_SUFFIXES)

def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

if __name__ == '__main__':
    paths = source_files()
    manifest = {'format': 1, 'question': 'durand1996.2',
                'project_path': ROOT.name+'/lean',
                'proof_status': 'source-reviewed-uncompiled',
                'files': {p.relative_to(ROOT).as_posix(): sha256(p) for p in paths}}
    manifest_path = ROOT/'submission-manifest.json'
    manifest_path.write_text(json.dumps(manifest, indent=2)+'\n')
    paths.append(manifest_path)
    with zipfile.ZipFile(ROOT/'submission.zip', 'w', zipfile.ZIP_DEFLATED) as archive:
        for path in sorted(paths):
            name = ROOT.name+'/'+path.relative_to(ROOT).as_posix()
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            archive.writestr(info, path.read_bytes())
    print(f'Packaged {len(paths)} files; project path {ROOT.name}/lean.')
