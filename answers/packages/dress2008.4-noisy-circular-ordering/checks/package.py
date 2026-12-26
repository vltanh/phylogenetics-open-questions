#!/usr/bin/env python3
"""Build or byte-check the deterministic source archive; does not submit it."""
import argparse
import hashlib
import io
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE = {"submission.zip", "submission.sha256", "submission-files.sha256"}
TEMP_SUFFIXES = {".aux", ".log", ".out", ".toc", ".pyc"}


def source_files():
    return [p for p in sorted(ROOT.rglob("*")) if p.is_file()
            and p.name not in EXCLUDE
            and p.suffix not in TEMP_SUFFIXES
            and not any(x in p.relative_to(ROOT).parts for x in ("__pycache__", ".lake"))]


def artifact():
    files = source_files()
    hashes = "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n"
                     for p in files)
    content = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in files}
    content["MANIFEST.sha256"] = hashes.encode()
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, value in sorted(content.items()):
            info = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, value, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    return stream.getvalue(), hashes, content


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    archive, hashes, content = artifact()
    digest = hashlib.sha256(archive).hexdigest()
    expected = {"submission.zip": archive,
                "submission.sha256": f"{digest}  submission.zip\n".encode(),
                "submission-files.sha256": hashes.encode()}
    for name, value in expected.items():
        path = ROOT / name
        if args.check:
            assert path.read_bytes() == value, f"Outdated artifact: {name}"
        else:
            path.write_bytes(value)
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        assert set(z.namelist()) == set(content)
        for name, value in content.items():
            assert z.read(name) == value
    print(f"{'Verified' if args.check else 'Built and verified'} {len(content)-1} source members; SHA-256 {digest}")


if __name__ == "__main__":
    main()
