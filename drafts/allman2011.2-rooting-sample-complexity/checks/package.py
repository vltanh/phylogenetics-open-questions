"""Build or check the deterministic Palomar payload; never executes Lean."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
TOP = ROOT.name


def digest(data):
    return hashlib.sha256(data).hexdigest()


def payload():
    names = ['README.md', 'RESEARCH.md', 'VERIFICATION.md', 'LICENSE', '.gitignore',
             'docs/paper.tex', 'docs/paper.pdf', 'checks/root_test.py',
             'checks/verify.py', 'checks/results.json', 'checks/package.py',
             'checks/verify_expansion.py', 'checks/expansion_results.json',
             'checks/verify_sign.py', 'checks/sign_results.json']
    for path in sorted((ROOT / 'lean').rglob('*')):
        if path.is_file() and '.lake' not in path.parts and '__pycache__' not in path.parts:
            names.append(path.relative_to(ROOT).as_posix())
    files = {name: (ROOT / name).read_bytes() for name in sorted(names)}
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


def check_alignment():
    targets = json.loads((ROOT/'lean/scripts/targets.json').read_text())
    config = json.loads((ROOT/'lean/palomar/RootingSamples/comparator.json').read_text())
    assert config['theorem_names'] == [f'RootingSamplesChallenge.{x}' for x in targets]
    metadata = (ROOT/'lean/palomar/RootingSamples/formalization.yaml').read_text()
    for name in targets:
        assert f'lean: "RootingSamplesChallenge.{name}"' in metadata, name
    assert 'v0.4' in metadata and 'uncompiled' in metadata


def main(check):
    check_alignment()
    files = payload()
    data = archive(files)
    checksum = f'{digest(data)}  submission.zip\n'.encode()
    outputs = {'MANIFEST.sha256': files['MANIFEST.sha256'],
               'submission.zip': data, 'submission.zip.sha256': checksum}
    for name, content in outputs.items():
        path = ROOT/name
        if check:
            assert path.read_bytes() == content, f'Stale payload: {name}'
        else:
            path.write_bytes(content)
    with zipfile.ZipFile(io.BytesIO(data)) as zf:
        assert sorted(zf.namelist()) == sorted(f'{TOP}/{x}' for x in files)
        for name, content in files.items():
            assert zf.read(f'{TOP}/{name}') == content, name
    print(f'{len(files)} archive files; {len(config_names())} aligned targets; '
          f'SHA-256 {digest(data)}')
    print('Package integrity checked; Lean and Palomar verification not run.')


def config_names():
    return json.loads((ROOT/'lean/scripts/targets.json').read_text())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    main(parser.parse_args().check)
