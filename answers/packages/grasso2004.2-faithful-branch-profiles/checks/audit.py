#!/usr/bin/env python3
"""Source and metadata audit. Does not compile or invoke Lean, Lake or Comparator."""
from pathlib import Path
import importlib.util
import json
import re
import sys
import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]


def main():
    script = ROOT / "lean/scripts/sync_submission.py"
    spec = importlib.util.spec_from_file_location("submission_sync", script)
    sync = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync)
    for path, text in sync.expected_files().items():
        assert path.read_text() == text, f"Generated file mismatch: {path}"
    records = sync.declarations()
    targets = [f"BranchProfilesChallenge.{name}" for name, _, _ in records]
    base = ROOT / "lean/palomar/BranchProfiles"
    config = json.loads((base / "comparator.json").read_text())
    assert config["theorem_names"] == targets
    assert len(set(targets)) == len(targets)
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    challenge = (base / "Challenge.lean").read_text()
    assert len(challenge.encode()) <= 100 * 1024
    assert len(challenge.splitlines()) <= 1000
    assert re.findall(r"(?m)^import (.+)$", challenge) == ["Mathlib"]
    assert len(re.findall(r"\bsorry\b", challenge)) == len(targets)
    for path in [ROOT / "lean/BranchProfiles/Defs.lean",
                 ROOT / "lean/BranchProfiles/Main.lean", base / "Solution.lean"]:
        assert not re.search(r"\b(?:sorry|admit|axiom|unsafe)\b", path.read_text()), path
    assert re.findall(r"(?m)^import (.+)$", (base / "Solution.lean").read_text()) == ["Mathlib"]
    metadata = yaml.safe_load((base / "formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/schema/formalization-v0.4.schema.json").read_text())
    jsonschema.Draft7Validator(schema).validate(metadata)
    assert metadata["version"] == "v0.4"
    assert metadata["project"]["authors"] == ["The-Anh Vu-Le"]
    assert metadata["classification"]["arxiv"]
    assert [x["lean"] for x in metadata["alignment"]["statements"]] == targets
    assert metadata["status"]["sorry_count"] == 0
    assert metadata["status"]["sorry_in_definitions"] == 0
    accepted_types = {"paper", "book", "web discussion", "folklore", "original-proof", "other"}
    for source in metadata["sources"]:
        assert source["type"] in accepted_types
        if source["type"] == "original-proof":
            assert source["relationship"] == "other"
    assert (ROOT / "LICENSE").is_file()
    manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
    assert manifest["name"] == "BranchProfiles"
    assert (ROOT / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    for package in manifest["packages"]:
        assert re.fullmatch("[0-9a-f]{40}", package["rev"])
    assert next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"] == \
        "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    report = {"theorem_targets": len(targets), "challenge_lines": len(challenge.splitlines()),
              "challenge_bytes": len(challenge.encode()), "source_sync": "pass",
              "metadata_schema": "official v0.4: pass", "admission_scan": "pass",
              "dependency_pins": "pass", "lean_compiled": False,
              "kernel_checked": False, "comparator_executed": False,
              "nanoda_executed": False}
    (ROOT / "checks/source-audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
