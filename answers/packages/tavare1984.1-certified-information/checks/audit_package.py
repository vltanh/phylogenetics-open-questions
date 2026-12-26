#!/usr/bin/env python3
"""Audit source fidelity/metadata and create a deterministic handoff archive.

This does not compile Lean or run Comparator/NanoDa. Requires PyYAML and
jsonschema, in addition to Python's standard library.
"""
import hashlib
import importlib.util
import json
import re
import sys
import zipfile
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def included(path):
    rel = path.relative_to(ROOT)
    if not path.is_file() or any(p in {"__pycache__", ".lake", "pdf-pages"} for p in rel.parts):
        return False
    if path.suffix in {".aux", ".log", ".out", ".toc", ".pyc"}:
        return False
    return path.name not in {"palomar-submission.zip", "palomar-submission.zip.sha256", "source-manifest.json"}


def main():
    import yaml
    import jsonschema

    spec = importlib.util.spec_from_file_location("sync", ROOT / "lean/scripts/sync_palomar.py")
    sync = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync)
    for path, text in sync.generated().items():
        assert path.read_text() == text, f"stale: {path}"
    source = sync.flattened()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", source)
    command_names = [m.group(1) for m in sync.declarations(source)]
    assert len(command_names) == len(set(command_names)), "duplicate declaration"
    assert all(name in command_names for name in sync.TARGETS)
    target = ROOT / "lean/palomar/CertifiedInformation"
    challenge = (target / "Challenge.lean").read_text()
    theorem_count = len(re.findall(r"(?m)^theorem ", source))
    assert len(re.findall(r"\bsorry\b", challenge)) == theorem_count
    metadata = yaml.safe_load((target / "formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
    jsonschema.validate(metadata, schema)
    config = json.loads((target / "comparator.json").read_text())
    assert config["definition_names"] == []
    fixed = [m.group(1) for m in sync.declarations(source) if not m.group().startswith("theorem ")]
    assert fixed == [m.group(1) for m in sync.declarations(challenge) if not m.group().startswith("theorem ")]
    assert config["enable_nanoda"] is True
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert metadata["status"]["sorry_count"] == 0
    assert json.loads((ROOT / "checks/verification.json").read_text())["passed"] is True
    pdf_review = json.loads((ROOT / "checks/pdf-review.json").read_text())
    assert pdf_review["visual_review_completed"] is True
    assert pdf_review["sha256"] == digest((ROOT / "docs/paper.pdf").read_bytes())
    report = {
        "passed": True,
        "scope": "source/metadata/archive audit; not Lean elaboration, kernel, or Comparator validation",
        "canonical_modules": len(sync.MODULES),
        "theorem_declarations": theorem_count,
        "comparator_targets": len(sync.TARGETS),
        "compared_definitions": len(fixed),
        "intentional_challenge_placeholders": theorem_count,
        "implementation_placeholders": 0,
        "custom_axiom_declarations": 0,
        "metadata_schema": "v0.4",
        "verification_record": "README.md",
    }
    (ROOT / "checks/package-audit.json").write_text(json.dumps(report, indent=2) + "\n")
    files = sorted((p for p in ROOT.rglob("*") if included(p)), key=lambda p: str(p.relative_to(ROOT)))
    manifest = {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in files}
    manifest_path = ROOT / "checks/source-manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    files.append(manifest_path)
    archive = ROOT / "palomar-submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for p in sorted(files, key=lambda p: str(p.relative_to(ROOT))):
            info = zipfile.ZipInfo(str(p.relative_to(ROOT)), date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            zf.writestr(info, p.read_bytes())
    with zipfile.ZipFile(archive) as zf:
        assert zf.testzip() is None
        assert set(zf.namelist()) == {str(p.relative_to(ROOT)) for p in files}
        for p in files:
            assert zf.read(str(p.relative_to(ROOT))) == p.read_bytes()
    archive_hash = digest(archive.read_bytes())
    (ROOT / "palomar-submission.zip.sha256").write_text(archive_hash + "  palomar-submission.zip\n")
    print(json.dumps({**report, "archive_files": len(files), "archive_bytes": archive.stat().st_size,
                      "archive_sha256": archive_hash}, indent=2))


if __name__ == "__main__":
    main()
