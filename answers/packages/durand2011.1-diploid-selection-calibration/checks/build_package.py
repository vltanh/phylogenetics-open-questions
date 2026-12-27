#!/usr/bin/env python3
"""Create a deterministic source/PDF archive; excludes generated TeX/cache files."""
from pathlib import Path
from hashlib import sha256
from io import BytesIO
import argparse
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE = {"palomar-submission.zip", "palomar-submission.zip.sha256", "MANIFEST.sha256"}


def sources():
    for path in sorted(ROOT.rglob("*")):
        rel = path.relative_to(ROOT)
        if not path.is_file() or path.name in EXCLUDE:
            continue
        if any(part in {".git", ".lake", "__pycache__", "tmp"} for part in rel.parts):
            continue
        if path.suffix in {".pyc", ".fls", ".fdb_latexmk", ".aux", ".log", ".out", ".toc", ".synctex"} or path.name.endswith(".synctex.gz"):
            continue
        yield rel.as_posix(), path.read_bytes()


def contents():
    files = dict(sources())
    manifest = "".join(f"{sha256(data).hexdigest()}  {name}\n" for name, data in files.items()).encode()
    files["MANIFEST.sha256"] = manifest
    buffer = BytesIO()
    with zipfile.ZipFile(buffer, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(f"{ROOT.name}/{name}", date_time=(2000, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    return manifest, buffer.getvalue()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    manifest, data = contents()
    archive = ROOT / "palomar-submission.zip"
    digest = sha256(data).hexdigest()
    checksum = f"{digest}  palomar-submission.zip\n".encode()
    expected = {ROOT / "MANIFEST.sha256": manifest, archive: data,
                ROOT / "palomar-submission.zip.sha256": checksum}
    for path, content in expected.items():
        if args.check:
            assert path.read_bytes() == content, f"Stale generated file: {path.name}"
        else:
            path.write_bytes(content)
    print(f"{'Checked' if args.check else 'Built'} {archive.name}: {digest}")


if __name__ == "__main__":
    main()
