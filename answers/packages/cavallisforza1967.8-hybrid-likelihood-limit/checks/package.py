#!/usr/bin/env python3
"""Build or check a deterministic portable source archive, excluding caches."""
import argparse
import hashlib
import io
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE = {"submission.zip", "submission.sha256", "MANIFEST.sha256"}


def source_files():
    return sorted(path for path in ROOT.rglob("*")
                  if path.is_file() and path.name not in EXCLUDE
                  and not {".lake", "__pycache__", ".git"}.intersection(path.relative_to(ROOT).parts)
                  and path.suffix not in {".pyc", ".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk"})


def payload():
    files = {path.relative_to(ROOT).as_posix(): path.read_bytes() for path in source_files()}
    manifest = "".join(hashlib.sha256(data).hexdigest() + "  " + name + "\n"
                       for name, data in sorted(files.items())).encode()
    files["MANIFEST.sha256"] = manifest
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in sorted(files.items()):
            entry = zipfile.ZipInfo(ROOT.name + "/" + name, (2026, 12, 1, 0, 0, 0))
            entry.compress_type = zipfile.ZIP_DEFLATED
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data)
    data = buffer.getvalue()
    checksum = (hashlib.sha256(data).hexdigest() + "  submission.zip\n").encode()
    return {ROOT / "MANIFEST.sha256": manifest, ROOT / "submission.zip": data,
            ROOT / "submission.sha256": checksum}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    outputs = payload()
    for path, data in outputs.items():
        if args.check:
            assert path.read_bytes() == data, "Stale archive: " + path.name
        else:
            path.write_bytes(data)
    with zipfile.ZipFile(ROOT / "submission.zip") as archive:
        assert archive.testzip() is None
        for name in archive.namelist():
            relative = Path(name).relative_to(ROOT.name)
            assert archive.read(name) == (ROOT / relative).read_bytes(), name
    print("PASS:", len(source_files()), "payload files plus manifest; every archive byte and member checked")
    print(outputs[ROOT / "submission.sha256"].decode().strip())


if __name__ == "__main__":
    main()
