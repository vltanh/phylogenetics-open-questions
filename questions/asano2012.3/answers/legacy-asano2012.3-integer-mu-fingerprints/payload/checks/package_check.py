#!/usr/bin/env python3
"""Static source, metadata and reproducible-archive checks; never runs Lean."""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
META = ROOT / "lean/palomar/MuFingerprint/formalization.yaml"
COMPARATOR = ROOT / "lean/palomar/MuFingerprint/comparator.json"
ARCHIVE = ROOT / "submission.zip"
MANIFEST = ROOT / "SHA256SUMS"


def payload():
    out = []
    for path in ROOT.rglob("*"):
        rel = path.relative_to(ROOT)
        if not path.is_file() or path in (ARCHIVE, MANIFEST):
            continue
        if any(part in ("__pycache__", ".lake", ".git") for part in rel.parts):
            continue
        if path.suffix in (".pyc", ".aux", ".log", ".out", ".toc"):
            continue
        out.append(path)
    return sorted(out, key=lambda p: str(p.relative_to(ROOT)))


def lean_without_comments(text):
    """Remove nested Lean block comments and line comments for the admission scan."""
    out, depth, i = [], 0, 0
    while i < len(text):
        pair = text[i:i+2]
        if pair == "/-":
            depth += 1
            i += 2
        elif depth and pair == "-/":
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif pair == "--":
            newline = text.find("\n", i)
            i = len(text) if newline < 0 else newline
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "Unclosed Lean comment"
    return "".join(out)


def checks(schema):
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_palomar.py")], check=True)
    spec = importlib.util.spec_from_file_location("sync_targets", ROOT / "lean/scripts/sync_palomar.py")
    sync = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync)
    target_count = len(sync.TARGETS)
    paths = list((ROOT / "lean/MuFingerprint").glob("*.lean"))
    paths.append(ROOT / "lean/palomar/MuFingerprint/Solution.lean")
    for path in paths:
        source = lean_without_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom)\b", source), path
        assert "MuFingerprint.Challenge" not in source, path
    challenge = (ROOT / "lean/palomar/MuFingerprint/Challenge.lean").read_text()
    assert len(re.findall(r"\bsorry\b", lean_without_comments(challenge))) == target_count
    assert re.findall(r"(?m)^public import (.+)$", challenge) == ["Mathlib"]
    comparator = json.loads(COMPARATOR.read_text())
    assert len(comparator["theorem_names"]) == target_count
    assert len(set(comparator["theorem_names"])) == target_count
    assert comparator["enable_nanoda"] is True
    # JSON is valid YAML; retaining this subset permits standard-library checks.
    metadata = json.loads(META.read_text())
    assert metadata["version"] == "v0.4"
    assert metadata["status"]["sorry_count"] == 0
    assert metadata["review"]["kernel_checked"] is False
    assert metadata["review"]["comparator_run"] is False
    assert metadata["review"]["nanoda_run"] is False
    assert len(metadata["alignment"]["statements"]) == target_count
    if schema:
        import jsonschema
        jsonschema.validate(metadata, json.loads(schema.read_text()))
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
    print(f"Static admissions, independent challenge, {target_count} targets and draft-status metadata: passed.")
    if schema:
        print("Official v0.4 metadata schema: passed.")


def write_archive(files):
    with zipfile.ZipFile(ARCHIVE, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for path in files:
            info = zipfile.ZipInfo(f"{ROOT.name}/{path.relative_to(ROOT)}", (1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    lines = []
    for path in files + [ARCHIVE]:
        lines.append(f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.relative_to(ROOT)}")
    MANIFEST.write_text("\n".join(lines) + "\n")


def verify_archive(files):
    with zipfile.ZipFile(ARCHIVE) as archive:
        names = [f"{ROOT.name}/{path.relative_to(ROOT)}" for path in files]
        assert archive.namelist() == names, "Archive member list differs from payload"
        assert archive.testzip() is None
        for path, name in zip(files, names):
            assert archive.read(name) == path.read_bytes(), f"Stale archive member: {name}"
    expected = {
        str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in files + [ARCHIVE]
    }
    actual = dict((name, digest) for digest, name in
                  (line.split("  ", 1) for line in MANIFEST.read_text().splitlines()))
    assert actual == expected, "Hash manifest differs from payload"
    print(f"Archive and SHA-256 manifest: passed ({len(files)} payload files).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate deterministic archive and hashes")
    parser.add_argument("--schema", type=Path, help="Local official v0.4.schema.json (requires jsonschema)")
    args = parser.parse_args()
    checks(args.schema)
    files = payload()
    if args.write:
        write_archive(files)
    verify_archive(files)
    print("Lean compilation, kernel, Comparator and NanoDa: NOT RUN.")


if __name__ == "__main__":
    main()
