#!/usr/bin/env python3
"""Deterministic archive and byte-for-byte verification, without Lean compilation."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import json,sys
root=Path(__file__).resolve().parents[1]
excluded={'submission.zip','SUBMISSION.json','SOURCE_MANIFEST.sha256'}
allowed={'.md','.py','.lean','.yaml','.json','.toml','.tex','.pdf'}
files=sorted(p for p in root.rglob('*') if p.is_file()
    and not any(x in p.parts for x in ['.lake','__pycache__'])
    and p.name not in excluded
    and (p.suffix in allowed or p.name in ['LICENSE','lean-toolchain']))
manifest=''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root).as_posix()}\n' for p in files)
archive=root/'submission.zip'
if '--check' in sys.argv:
    assert (root/'SOURCE_MANIFEST.sha256').read_text()==manifest
    with ZipFile(archive) as z:
        assert set(z.namelist())=={p.relative_to(root).as_posix() for p in files}|{'SOURCE_MANIFEST.sha256'}
        for p in files: assert z.read(p.relative_to(root).as_posix())==p.read_bytes()
        assert z.read('SOURCE_MANIFEST.sha256').decode()==manifest
    assert json.loads((root/'SUBMISSION.json').read_text())['sha256']==sha256(archive.read_bytes()).hexdigest()
else:
    (root/'SOURCE_MANIFEST.sha256').write_text(manifest)
    with ZipFile(archive,'w',compression=ZIP_DEFLATED,compresslevel=9) as z:
        for rel,data in [(p.relative_to(root).as_posix(),p.read_bytes()) for p in files]+[('SOURCE_MANIFEST.sha256',manifest.encode())]:
            info=ZipInfo(rel,(2026,11,29,0,0,0));info.compress_type=ZIP_DEFLATED;info.external_attr=0o100644<<16
            z.writestr(info,data)
    meta={'question':'allison1994.3','archive':'submission.zip','sha256':sha256(archive.read_bytes()).hexdigest(),
          'project_path':'lean','challenge_module':'PosteriorMask.Challenge','solution_module':'PosteriorMask.Solution',
          'comparator':'lean/palomar/PosteriorMask/comparator.json','targets':25,
          'formal_status':'25 targets verified by pinned Lean and sandboxed default-kernel Comparator','external_submission':False}
    (root/'SUBMISSION.json').write_text(json.dumps(meta,indent=2)+'\n')
print(f'{len(files)} source files + manifest; archive byte check passed' if '--check' in sys.argv else f'Packaged {len(files)} source files + manifest')
