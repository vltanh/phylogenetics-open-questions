#!/usr/bin/env python3
"""Build/check a deterministic, self-contained Palomar source archive.

The script does not run Lean, Comparator, NanoDa, or an external submission.
Metadata validation requires PyYAML and jsonschema; all other checks are stdlib.
"""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "submission"
ARCHIVE = OUT / "palomar-submission.zip"
SKIP_PARTS = {"submission", ".git", ".lake", "__pycache__"}
SKIP_SUFFIXES = {".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".synctex.gz", ".pyc"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_files():
    result = {}
    for path in sorted(ROOT.rglob("*")):
        relative = path.relative_to(ROOT)
        if not path.is_file() or set(relative.parts) & SKIP_PARTS:
            continue
        if any(path.name.endswith(suffix) for suffix in SKIP_SUFFIXES):
            continue
        result[relative.as_posix()] = path.read_bytes()
    assert "LICENSE" in result
    assert "docs/paper.pdf" in result
    assert "lean/lake-manifest.json" in result
    return result


def check_metadata():
    import jsonschema
    import yaml
    data = yaml.safe_load((ROOT / "lean/palomar/ConsensusPosterior/formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/schema/v0.4.schema.json").read_text())
    jsonschema.Draft7Validator(schema).validate(data)
    statements = data["alignment"]["statements"]
    config = json.loads((ROOT / "lean/palomar/ConsensusPosterior/comparator.json").read_text())
    assert [s["lean"] for s in statements] == config["theorem_names"]
    assert all(";" not in s["lean"] and " " not in s["lean"] for s in statements)
    assert data["verification"]["lean_compiled"] is False
    assert data["verification"]["comparator_run"] is False
    assert data["verification"]["nanoda_run"] is False
    assert len(statements) == 27


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_palomar.py"), "--check"], check=True)
    check_metadata()
    report = json.loads((ROOT / "checks/verification.json").read_text())
    assert report["status"] == "passed" and report["assertions"] == 5608
    files = source_files()
    manifest = "".join(f"{digest(data)}  {name}\n" for name, data in files.items()).encode()
    expected = {**files, "MANIFEST.sha256": manifest}
    if not args.check:
        OUT.mkdir(exist_ok=True)
        with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
            for name, data in sorted(expected.items()):
                info = zipfile.ZipInfo(name, (2026, 1, 1, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o644 << 16
                archive.writestr(info, data)
        (OUT / "SHA256SUMS").write_text(f"{digest(ARCHIVE.read_bytes())}  {ARCHIVE.name}\n")
    with zipfile.ZipFile(ARCHIVE) as archive:
        assert archive.testzip() is None
        assert set(archive.namelist()) == set(expected)
        for name, data in expected.items():
            assert archive.read(name) == data, f"outdated archive entry: {name}"
    assert (OUT / "SHA256SUMS").read_text() == f"{digest(ARCHIVE.read_bytes())}  {ARCHIVE.name}\n"
    print(json.dumps({"archive":str(ARCHIVE.relative_to(ROOT)), "files":len(files),
        "archive_sha256":digest(ARCHIVE.read_bytes()), "metadata_schema":"v0.4 passed",
        "exact_source_and_archive_match":True, "lean_compiled":False,
        "comparator_run":False, "nanoda_run":False}))


if __name__ == "__main__":
    main()
