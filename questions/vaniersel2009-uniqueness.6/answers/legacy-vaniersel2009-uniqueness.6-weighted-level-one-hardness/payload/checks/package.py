#!/usr/bin/env python3
"""Create a reproducible Palomar draft archive, including checks and manuscript."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parent.parent
ARCHIVE = ROOT/'palomar-submission.zip'
EXCLUDED = {'.git','.lake','__pycache__'}
TEMP_SUFFIXES = {'.pyc','.aux','.log','.out','.toc','.synctex.gz'}


def main():
    paths = [p for p in sorted(ROOT.rglob('*')) if p.is_file()
             and not (set(p.relative_to(ROOT).parts)&EXCLUDED)
             and p.suffix not in TEMP_SUFFIXES
             and p.name not in {'palomar-submission.zip','submission-manifest.json'}]
    manifest = {'format':'Palomar draft source archive', 'lean_compiled':False,
                'comparator_run':False, 'nanoda_run':False,
                'files':[{'path':str(p.relative_to(ROOT)),
                          'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in paths]}
    manifest_path = ROOT/'submission-manifest.json'
    manifest_path.write_text(json.dumps(manifest,indent=2)+'\n')
    with zipfile.ZipFile(ARCHIVE,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as archive:
        for path in paths+[manifest_path]:
            info = zipfile.ZipInfo(str(path.relative_to(ROOT)),date_time=(2026,11,30,0,0,0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info,path.read_bytes())
    print(f'Created {ARCHIVE.name}: {len(paths)+1} files, {ARCHIVE.stat().st_size} bytes; '
          'no build or verification receipt claimed.')


if __name__ == '__main__':
    main()
