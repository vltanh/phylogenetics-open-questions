"""Build or check the deterministic Palomar package without executing Lean."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def payload():
    names = ['README.md', 'RESEARCH.md', 'VERIFICATION.md', 'PALOMAR.md', 'LICENSE', '.gitignore',
             'docs/paper.tex', 'docs/paper.pdf']
    for directory in ('lean', 'checks', 'tools', 'examples'):
        for path in sorted((ROOT/directory).rglob('*')):
            if path.is_file() and not any(part in ('.lake', '__pycache__') for part in path.parts):
                names.append(path.relative_to(ROOT).as_posix())
    files = {name: (ROOT/name).read_bytes() for name in sorted(set(names))}
    files['MANIFEST.sha256'] = ''.join(
        f'{digest(data)}  {name}\n' for name, data in files.items()).encode()
    return files


def archive(files):
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(f'{ROOT.name}/{name}', (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            zf.writestr(info, data)
    return buffer.getvalue()


def check_alignment():
    targets = json.loads((ROOT/'lean/scripts/targets.json').read_text())
    config = json.loads((ROOT/'lean/palomar/ScaledReconciliation/comparator.json').read_text())
    expected = [f'ScaledReconciliationChallenge.{t["name"]}' for t in targets]
    assert config['theorem_names'] == expected
    metadata = (ROOT/'lean/palomar/ScaledReconciliation/formalization.yaml').read_text()
    assert all(name in metadata for name in expected)
    assert 'v0.4' in metadata and 'uncompiled' in metadata
    return len(targets)


def main(check):
    targets = check_alignment()
    files = payload()
    data = archive(files)
    outputs = {'MANIFEST.sha256': files['MANIFEST.sha256'], 'submission.zip': data,
               'submission.zip.sha256': f'{digest(data)}  submission.zip\n'.encode()}
    for name, content in outputs.items():
        if check:
            assert (ROOT/name).read_bytes() == content, f'Stale archive artifact: {name}'
        else:
            (ROOT/name).write_bytes(content)
    with zipfile.ZipFile(io.BytesIO(data)) as zf:
        assert sorted(zf.namelist()) == sorted(f'{ROOT.name}/{name}' for name in files)
        for name, content in files.items():
            assert zf.read(f'{ROOT.name}/{name}') == content
    print(f'{len(files)} archive files; {targets} aligned targets; SHA-256 {digest(data)}')
    print('Package integrity checked; no Lean compilation or Palomar verification was run.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    main(parser.parse_args().check)
