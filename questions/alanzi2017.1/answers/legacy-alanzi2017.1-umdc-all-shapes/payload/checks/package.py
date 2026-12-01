"""Build/check a deterministic Palomar payload; does not execute Lean."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
TOP = ROOT.name
REQUIRED = (
    'README.md', 'RESEARCH.md', 'VERIFICATION.md', 'LICENSE',
    'docs/paper.tex', 'docs/paper.pdf', 'checks/verify.py', 'checks/results.json',
    'tools/witness.py',
    'lean/lakefile.toml', 'lean/lake-manifest.json', 'lean/lean-toolchain',
    'lean/palomar/UMDCBias/Challenge.lean',
    'lean/palomar/UMDCBias/Solution.lean',
    'lean/palomar/UMDCBias/comparator.json',
    'lean/palomar/UMDCBias/formalization.yaml',
)
OMIT_DIRS = {'.lake', '__pycache__', '.git', 'node_modules'}
OMIT_SUFFIXES = {'.pyc', '.pyo', '.olean', '.ilean', '.trace', '.o',
                 '.aux', '.log', '.out', '.fls', '.fdb_latexmk', '.synctex.gz'}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_alignment():
    targets = json.loads((ROOT / 'lean/scripts/targets.json').read_text())
    config = json.loads((ROOT / 'lean/palomar/UMDCBias/comparator.json').read_text())
    assert config['theorem_names'] == ['UMDCBiasChallenge.' + t['name'] for t in targets]
    metadata = (ROOT / 'lean/palomar/UMDCBias/formalization.yaml').read_text()
    for target in targets:
        name = 'UMDCBiasChallenge.' + target['name']
        assert re.search(r'\blean:\s*[\"\']?' + re.escape(name) + r'[\"\']?(?:\n|$)',
                         metadata), name
    assert 'v0.4' in metadata and 'uncompiled' in metadata
    subprocess.run([sys.executable, str(ROOT / 'lean/scripts/sync_interfaces.py'), '--check'],
                   cwd=ROOT, check=True)
    return targets


def payload():
    for name in REQUIRED:
        assert (ROOT / name).is_file(), f'Missing required payload: {name}'
    paths = {ROOT / name for name in REQUIRED}
    for name in ('README.md', 'RESEARCH.md', 'VERIFICATION.md', 'LICENSE', '.gitignore'):
        path = ROOT / name
        if path.is_file():
            paths.add(path)
    for directory in ('lean', 'docs', 'checks', 'tools', 'examples'):
        for path in (ROOT / directory).rglob('*'):
            relative = path.relative_to(ROOT)
            if not path.is_file() or any(part in OMIT_DIRS for part in relative.parts):
                continue
            if any(path.name.endswith(suffix) for suffix in OMIT_SUFFIXES):
                continue
            assert not path.is_symlink(), f'Unexpected symlink: {relative}'
            paths.add(path)
    files = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in sorted(paths)}
    files['MANIFEST.sha256'] = ''.join(
        f'{digest(data)}  {name}\n' for name, data in files.items()).encode()
    return files


def archive(files):
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(f'{TOP}/{name}', (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            zf.writestr(info, data)
    return buffer.getvalue()


def main(check):
    targets = check_alignment()
    files = payload()
    data = archive(files)
    outputs = {
        'MANIFEST.sha256': files['MANIFEST.sha256'],
        'submission.zip': data,
        'submission.zip.sha256': f'{digest(data)}  submission.zip\n'.encode(),
    }
    for name, content in outputs.items():
        path = ROOT / name
        if check:
            assert path.read_bytes() == content, f'Stale payload: {name}'
        else:
            path.write_bytes(content)
    with zipfile.ZipFile(io.BytesIO(data)) as zf:
        assert sorted(zf.namelist()) == sorted(f'{TOP}/{name}' for name in files)
        for name, content in files.items():
            assert zf.read(f'{TOP}/{name}') == content, name
    print(f'{len(files)} archive files; {len(targets)} aligned targets; SHA-256 {digest(data)}')
    print('Package integrity checked. Lean, Comparator, NanoDa and registry submission not run.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    main(parser.parse_args().check)
