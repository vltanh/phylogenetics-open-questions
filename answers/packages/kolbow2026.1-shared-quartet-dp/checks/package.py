#!/usr/bin/env python3
"""Rebuild the checked source snapshot and its delivery manifests."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
DELIVERY = ROOT / 'submission'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def source_files():
    excluded = {'submission', '.lake', '__pycache__', '.git'}
    suffixes = {'.pyc', '.olean', '.ilean', '.aux', '.log', '.out', '.fls', '.fdb_latexmk'}
    return [p for p in sorted(ROOT.rglob('*')) if p.is_file()
            and not any(x in excluded for x in p.relative_to(ROOT).parts)
            and p.suffix not in suffixes]

def main():
    manifest_path = DELIVERY / 'manifest.json'
    old = json.loads(manifest_path.read_text())
    historical = old.get('original_intake') or {k: old[k] for k in (
        'source_commit', 'source_tree', 'source_branch', 'review_branch', 'review_base_commit') if k in old}
    files = source_files()
    entries = [dict(path=p.relative_to(ROOT).as_posix(), bytes=p.stat().st_size, sha256=digest(p)) for p in files]
    (DELIVERY/'source-files.sha256').write_text(''.join(f'{x["sha256"]}  {x["path"]}\n' for x in entries))
    archive = DELIVERY/'source.zip'
    with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in files:
            info = zipfile.ZipInfo(p.relative_to(ROOT).as_posix(), date_time=(2000,1,1,0,0,0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            z.writestr(info, p.read_bytes())
    manifest = dict(question_id='kolbow2026.1', result_status='Claimed',
        submission_state='prepared; not externally submitted',
        repository='vltanh/phylogenetics-open-questions',
        source_repository_url='https://github.com/vltanh/phylogenetics-open-questions',
        original_intake=historical,
        checked_snapshot='Current canonical package, repaired and kernel-checked during integration; original_intake identifies the historical PR source, not the archive bytes.',
        canonical_directory='drafts/kolbow2026.1-shared-quartet-dp',
        project_path='lean', metadata_path='lean/formalization.yaml',
        comparator_path='lean/palomar/SharedQuartet/comparator.json', paper_path='docs/paper.pdf',
        lean_toolchain='leanprover/lean4:v4.37.0-rc1',
        mathlib_revision='31ce06eaadf4a200c0e1407c5f10953cf606b8f8',
        archive=dict(path='source.zip', bytes=archive.stat().st_size, sha256=digest(archive)),
        source_files=entries,
        note='Archive paths are relative to the isolated question root. The delivery wrapper is excluded to avoid self-referential hashes.')
    manifest_path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False)+'\n')
    delivery_files=[DELIVERY/x for x in ('README.md','manifest.json','source-files.sha256','source.zip','verification.json')]
    (DELIVERY/'SHA256SUMS').write_text(''.join(f'{digest(p)}  {p.name}\n' for p in delivery_files))
    with zipfile.ZipFile(archive) as z:
        assert z.namelist()==[x['path'] for x in entries]
        for p in files:
            assert z.read(p.relative_to(ROOT).as_posix()) == p.read_bytes()
    print(f'package PASS: {len(files)} source files; archive SHA-256 {digest(archive)}')

if __name__ == '__main__':
    main()
