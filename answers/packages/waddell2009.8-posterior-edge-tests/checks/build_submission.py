#!/usr/bin/env python3
"""Build and verify a deterministic, self-contained source submission archive."""
from pathlib import Path
import hashlib
import json
import sys
import zipfile


def excluded(path: Path) -> bool:
    return any(p in {'.git', '.lake', '__pycache__', 'rendered', 'renders', 'tmp'} for p in path.parts) or path.name in {
        'submission.zip', 'submission.zip.sha256', 'MANIFEST.sha256',
    } or path.suffix in {'.aux', '.log', '.out', '.toc', '.fls', '.fdb_latexmk', '.pyc', '.synctex.gz'}


def build(root: Path) -> None:
    files = sorted(p for p in root.rglob('*') if p.is_file() and not excluded(p.relative_to(root)))
    required = ['README.md', 'docs/paper.tex', 'docs/paper.pdf', 'lean/lakefile.toml', 'lean/lean-toolchain', 'LICENSE']
    for rel in required:
        if not (root / rel).is_file():
            raise SystemExit(f'Missing required file: {rel}')
    comparators = list((root/'lean'/'palomar').glob('*/comparator.json'))
    if len(comparators) != 1:
        raise SystemExit('Expected exactly one comparator configuration')
    cfg = json.loads(comparators[0].read_text())
    if cfg.get('permitted_axioms') != ['propext', 'Quot.sound', 'Classical.choice']:
        if set(cfg.get('permitted_axioms', [])) != {'propext', 'Quot.sound', 'Classical.choice'}:
            raise SystemExit('Unexpected permitted axioms')
    if not cfg.get('enable_nanoda'):
        raise SystemExit('Independent kernel checking must remain enabled')
    manifest = root / 'MANIFEST.sha256'
    manifest.write_text(''.join(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root).as_posix()}\n' for p in files))
    archive = root / 'submission.zip'
    with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(files + [manifest]):
            info = zipfile.ZipInfo(p.relative_to(root).as_posix(), (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes())
    with zipfile.ZipFile(archive) as z:
        assert set(z.namelist()) == {p.relative_to(root).as_posix() for p in files + [manifest]}
        for p in files + [manifest]:
            assert z.read(p.relative_to(root).as_posix()) == p.read_bytes()
        assert z.testzip() is None
    checksum = hashlib.sha256(archive.read_bytes()).hexdigest()
    (root/'submission.zip.sha256').write_text(f'{checksum}  submission.zip\n')
    print(json.dumps({'package': root.name, 'payload_files': len(files) + 1,
                      'targets': len(cfg['theorem_names']), 'bytes': archive.stat().st_size,
                      'sha256': checksum}))


if __name__ == '__main__':
    root = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
    build(root)
