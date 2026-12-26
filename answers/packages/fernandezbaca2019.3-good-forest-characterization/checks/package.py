#!/usr/bin/env python3
"""Audit and deterministically package the source draft; never invoke Lean."""
import hashlib
import json
from pathlib import Path
import re
import zipfile
import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT / "lean/palomar/GoodForest"
BLOCKED = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe)\b")


def strip_comments(text):
    text = re.sub(r"/\-[\s\S]*?\-/", "", text)
    return re.sub(r"--[^\n]*", "", text)


def signatures(text):
    return {m.group(1): " ".join(m.group(2).split()) for m in re.finditer(
        r"\btheorem\s+(\w+)\b([\s\S]*?)\s*:=\s*by", strip_comments(text))}


def audit():
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    config = json.loads((PAL / "comparator.json").read_text())
    meta = yaml.safe_load((PAL / "formalization.yaml").read_text())
    challenge_signatures = signatures(challenge)
    solution_signatures = signatures(solution)
    expected = {x.rsplit(".", 1)[1] for x in config["theorem_names"]}
    assert set(challenge_signatures) == set(solution_signatures) == expected
    assert challenge_signatures == solution_signatures
    library = {}
    proof_files = sorted((ROOT / "lean/GoodForest").glob("*.lean"))
    for path in proof_files:
        library.update(signatures(path.read_text()))
        assert not BLOCKED.search(strip_comments(path.read_text())), path
    assert not BLOCKED.search(strip_comments(solution))
    for name in expected:
        assert challenge_signatures[name] == library[name], name
    assert set(config["theorem_names"]) == {
        x["lean"] for x in meta["alignment"]["statements"]}
    assert re.findall(r"^import (.+)$", challenge, re.M) == ["GoodForest.Defs", "GoodForest.Models", "GoodForest.DynamicDefs"]
    assert re.findall(r"^import (.+)$", (ROOT / "lean/GoodForest/Defs.lean").read_text(), re.M) == ["Mathlib"]
    assert re.findall(r"^import (.+)$", (ROOT / "lean/GoodForest/Models.lean").read_text(), re.M) == ["GoodForest.Defs"]
    assert len(re.findall(r"\bsorry\b", strip_comments(challenge))) == len(expected)
    jsonschema.validate(meta, json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text()))
    assert (ROOT / "docs/paper.pdf").is_file(), "Final archive requires the rendered paper"
    checks = json.loads((ROOT / "checks/verification.json").read_text())
    assert checks["status"] == "passed"
    dynamic_checks = json.loads((ROOT / "checks/dynamic-verification.json").read_text())
    assert dynamic_checks["status"] == "passed"
    report = {
        "status": "pass", "targets": len(expected),
        "signature_alignment": "Library = Challenge = Solution",
        "independent_challenge": "canonical pure definitions only",
        "proved_source_holes_or_new_axioms": 0,
        "metadata_schema": "official v0.4: pass",
        "paper_alignment": "eight numbered finite graph/copy results; 26 statement entries",
        "pdf_present": True,
        "independent_checks": checks,
        "dynamic_checks": dynamic_checks,
        "check_scope": "source, metadata, and independent finite checks",
        "comparator_run": False, "nanoda_run": False,
    }
    (ROOT / "checks/source-audit.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def included(path):
    rel = path.relative_to(ROOT)
    if any(part in {".lake", "__pycache__", ".git"} for part in rel.parts):
        return False
    if path.name in {"submission.zip", "submission.sha256", "submission-manifest.json"}:
        return False
    return path.suffix not in {".pyc", ".aux", ".log", ".out", ".toc", ".fdb_latexmk", ".fls"}


def package():
    report = audit()
    files = sorted(p for p in ROOT.rglob("*") if p.is_file() and included(p))
    manifest = {"algorithm": "sha256", "files": [
        {"path": str(p.relative_to(ROOT)), "bytes": p.stat().st_size,
         "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in files]}
    manifest_path = ROOT / "submission-manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    files.append(manifest_path)
    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(files):
            info = zipfile.ZipInfo(ROOT.name + "/" + str(p.relative_to(ROOT)), (1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            z.writestr(info, p.read_bytes())
    with zipfile.ZipFile(archive) as z:
        for p in files:
            assert z.read(ROOT.name + "/" + str(p.relative_to(ROOT))) == p.read_bytes()
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (ROOT / "submission.sha256").write_text(digest + "  submission.zip\n")
    print(json.dumps({"audit": report, "files": len(files), "archive_sha256": digest}, indent=2))


if __name__ == "__main__":
    package()
