#!/usr/bin/env python3
"""Build and verify a deterministic source-only Palomar package, without Lean."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parent.parent
NAME = "holder2011.2-unrealizable-map"
STAMP = (2026, 11, 29, 0, 0, 0)


def included(path):
    rel = path.relative_to(ROOT)
    return (path.is_file() and "submission" not in rel.parts
            and ".lake" not in rel.parts and "__pycache__" not in rel.parts
            and path.suffix not in {".aux", ".log", ".out", ".pyc"})


def main():
    report = json.loads((ROOT / "checks/source_audit.json").read_text())
    assert report["proof_source_admissions"] == 0
    for relative, expected in report["source_sha256"].items():
        assert hashlib.sha256((ROOT / relative).read_bytes()).hexdigest() == expected, relative
    paths = sorted(p for p in ROOT.rglob("*") if included(p))
    hashes = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    manifest = "".join(f"{digest}  {path}\n" for path, digest in hashes.items())
    dest = ROOT / "submission"
    dest.mkdir(exist_ok=True)
    (dest / "MANIFEST.sha256").write_text(manifest)
    archive = dest / f"{NAME}-palomar.zip"
    with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for path in paths:
            info = zipfile.ZipInfo(f"{NAME}/{path.relative_to(ROOT).as_posix()}", STAMP)
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, path.read_bytes())
        info = zipfile.ZipInfo(f"{NAME}/MANIFEST.sha256", STAMP)
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        z.writestr(info, manifest)
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert len(z.namelist()) == len(hashes) + 1
        for relative, expected in hashes.items():
            assert hashlib.sha256(z.read(f"{NAME}/{relative}")).hexdigest() == expected
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (dest / "archive.sha256").write_text(f"{digest}  {archive.name}\n")
    print(json.dumps({"archive": str(archive.relative_to(ROOT)), "source_files": len(paths),
                      "bytes": archive.stat().st_size, "sha256": digest, "integrity": "passed"}, indent=2))


if __name__ == "__main__":
    main()
