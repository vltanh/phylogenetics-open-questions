#!/usr/bin/env python3
"""Build or byte-check the deterministic self-contained Palomar draft archive."""
from pathlib import Path
import argparse
import hashlib
import io
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OMIT = {"submission.zip", "submission.sha256", "MANIFEST.sha256"}
TEMP_SUFFIXES = {".aux", ".fdb_latexmk", ".fls", ".log", ".out", ".pyc"}


def sources():
    return [p for p in sorted(ROOT.rglob("*")) if p.is_file()
            and p.name not in OMIT and p.suffix not in TEMP_SUFFIXES
            and "__pycache__" not in p.parts and ".lake" not in p.parts]


def assemble():
    paths = sources()
    files = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in paths}
    manifest = "".join(hashlib.sha256(data).hexdigest() + "  " + name + "\n"
                       for name, data in files.items()).encode()
    files["MANIFEST.sha256"] = manifest
    output = io.BytesIO()
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(ROOT.name + "/" + name, date_time=(2000, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    return output.getvalue(), manifest, files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    archive, manifest, files = assemble()
    digest = hashlib.sha256(archive).hexdigest()
    checksum = digest + "  submission.zip\n"
    if args.check:
        assert (ROOT / "submission.zip").read_bytes() == archive, "Archive differs from current source"
        assert (ROOT / "MANIFEST.sha256").read_bytes() == manifest, "Manifest is stale"
        assert (ROOT / "submission.sha256").read_text() == checksum, "Checksum is stale"
    else:
        (ROOT / "submission.zip").write_bytes(archive)
        (ROOT / "MANIFEST.sha256").write_bytes(manifest)
        (ROOT / "submission.sha256").write_text(checksum)
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        assert z.testzip() is None
        assert sorted(z.namelist()) == sorted(ROOT.name + "/" + name for name in files)
        for name, data in files.items():
            assert z.read(ROOT.name + "/" + name) == data
    print(json.dumps({"status": "verified" if args.check else "built-and-verified",
                      "archive": "submission.zip", "sha256": digest,
                      "archive_members": len(files), "bytes": len(archive),
                      "lean_compiled": False}, indent=2))


if __name__ == "__main__":
    main()
