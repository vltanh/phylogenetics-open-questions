#!/usr/bin/env python3
"""Review package interfaces, pinned dependencies and catalogue integration.

These are static source checks, not Lean elaboration or kernel verification.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

import yaml

ROOT = Path(__file__).resolve().parents[2]
PACKAGES = (
    ("ravi1998.2-small-subset-median-barrier", "MedianBarrier", "ravi1998.2"),
    ("tazehkand2012.4-fasttree-approximation", "FastTree", "tazehkand2012.4"),
    ("li2014.3-minimal-shared-clusters", "SharedClusters", "li2014.3"),
)


def strip_comments(text: str) -> str:
    output, depth, pos = [], 0, 0
    while pos < len(text):
        if text.startswith("/-", pos):
            depth += 1
            pos += 2
        elif depth and text.startswith("-/", pos):
            depth -= 1
            pos += 2
        elif depth:
            pos += 1
        elif text.startswith("--", pos):
            end = text.find("\n", pos)
            pos = len(text) if end < 0 else end
        else:
            output.append(text[pos])
            pos += 1
    assert depth == 0, "Unclosed Lean comment"
    return "".join(output)


def signatures(code: str) -> dict[str, str]:
    return {name: re.sub(r"\s+", " ", statement).strip()
            for name, statement in re.findall(
                r"(?m)^theorem\s+(\w+)(.*?)(?::=\s*by)", code, re.S)}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path)
    args = parser.parse_args()
    validator, schema_hash = None, None
    if args.schema:
        import jsonschema
        raw = args.schema.read_bytes()
        schema_hash = hashlib.sha256(raw).hexdigest()
        validator = jsonschema.Draft202012Validator(json.loads(raw))
    with (ROOT / "questions.tsv").open() as handle:
        questions = {r["id"]: r for r in csv.DictReader(handle, delimiter="\t")}
    with (ROOT / "drafts.tsv").open() as handle:
        drafts = {r["Directory"]: r for r in csv.DictReader(handle, delimiter="\t")}
    records = []
    for directory, namespace, qid in PACKAGES:
        package = ROOT / "drafts" / directory
        lean = package / "lean"
        palomar = lean / "palomar" / namespace
        metadata = yaml.safe_load((palomar / "formalization.yaml").read_text())
        config = json.loads((palomar / "comparator.json").read_text())
        if validator:
            validator.validate(metadata)
        targets = config["theorem_names"]
        assert len(targets) == len(set(targets)) and targets
        assert [s["lean"] for s in metadata["alignment"]["statements"]] == targets
        assert all(s["status"] == "source-reviewed-uncompiled"
                   for s in metadata["alignment"]["statements"])
        assert "axioms" not in metadata["status"], "Unexecuted axiom audit reported"
        assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
        assert config["enable_nanoda"] is True
        assert (lean / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
        lake = tomllib.loads((lean / "lakefile.toml").read_text())
        assert any(r["name"] == "mathlib" and r["rev"] == "v4.37.0-rc1" for r in lake["require"])
        manifest = json.loads((lean / "lake-manifest.json").read_text())
        mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
        assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
        challenge = strip_comments((palomar / "Challenge.lean").read_text())
        solution = strip_comments((palomar / "Solution.lean").read_text())
        challenge_signatures, solution_signatures = signatures(challenge), signatures(solution)
        assert challenge_signatures == solution_signatures, "Challenge/Solution signatures differ"
        assert set(challenge_signatures) == {name.rsplit(".", 1)[1] for name in targets}
        assert len(re.findall(r"\bsorry\b", challenge)) == len(targets)
        imports = re.findall(r"(?m)^import\s+(\S+)", challenge)
        allowed_definitions = {"Mathlib", f"{namespace}.Defs", f"{namespace}.RunDefs"}
        assert all(name in allowed_definitions for name in imports), imports
        for name in set(imports) - {"Mathlib"} | {f"{namespace}.Defs"}:
            defs = strip_comments((lean / (name.replace(".", "/") + ".lean")).read_text())
            assert not re.search(r"(?m)^\s*(?:theorem|lemma)\s", defs), name
        proof_files = 0
        for source in lean.rglob("*.lean"):
            code = strip_comments(source.read_text())
            if source.name != "Challenge.lean":
                proof_files += 1
                assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", code), source
                assert not re.search(r"(?m)^import .*\.Challenge\s*$", code), source
        local_report = None
        checkers = [package / "checks/check_package.py", lean / "scripts/check_package.py"]
        checker = next((p for p in checkers if p.is_file()), None)
        if checker:
            command = [sys.executable, "-B", str(checker)]
            if args.schema and "--schema" in checker.read_text():
                command += ["--schema", str(args.schema.resolve())]
            checked = subprocess.run(command, cwd=package,
                                     check=True, capture_output=True, text=True)
            local_report = json.loads(checked.stdout)
        assert (package / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
        assert (package / "LICENSE").read_bytes() == (ROOT / "docs/LICENSE").read_bytes()
        assert questions[qid]["status"] in {"partial", "claimed"}
        assert f"drafts/{directory}" in questions[qid]["drafts"].split()
        assert drafts[f"drafts/{directory}"]["Review"] == "Source-reviewed (uncompiled)"
        assert qid in drafts[f"drafts/{directory}"]["Settles"] + drafts[f"drafts/{directory}"]["Advances"]
        records.append({"directory": directory, "question_id": qid,
                        "targets": len(targets), "proof_source_files": proof_files,
                        "source_checks": local_report,
                        "metadata_schema_validated": bool(validator)})
    report = {"status": "passed", "packages": records,
              "total_targets": sum(r["targets"] for r in records),
              "official_schema_sha256": schema_hash,
              "lean_compiled": False, "kernel_replay_run": False,
              "axiom_audit_run": False, "comparator_run": False,
              "nanoda_run": False, "palomar_submitted": False}
    (ROOT / "tools/checks/package_round4.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": "passed", "packages": len(records),
                      "targets": report["total_targets"],
                      "metadata_schema_validated": bool(validator),
                      "Lean_compilation": "not run"}, indent=2))


if __name__ == "__main__":
    main()
