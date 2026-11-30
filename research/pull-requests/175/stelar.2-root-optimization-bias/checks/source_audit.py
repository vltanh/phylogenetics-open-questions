#!/usr/bin/env python3
"""Portable statement, admission, dependency-pin, and optional schema audit.

This audit does not compile Lean, inspect elaborated axioms, or run Comparator.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "lean" / "palomar" / "RootOptimization"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path,
                        help="Official v0.4 schema, or a dispatcher beside v0.4.schema.json")
    args = parser.parse_args()
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_submission.py"), "--check"],
                   check=True, stdout=subprocess.PIPE, text=True)
    targets = json.loads((PALOMAR / "targets.json").read_text())
    config = json.loads((PALOMAR / "comparator.json").read_text())
    names = ["RootOptimizationChallenge." + t["name"] for t in targets]
    assert config["theorem_names"] == names and len(set(names)) == 32
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    assert (ROOT / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    assert 'rev = "v4.37.0-rc1"' in (ROOT / "lean/lakefile.toml").read_text()
    proof_files = list((ROOT / "lean/RootOptimization").glob("*.lean")) + [PALOMAR / "Solution.lean"]
    admission = re.compile(r"\b(?:sorry|admit|native_decide)\b|(?m:^\s*axiom\b)")
    for p in proof_files:
        assert not admission.search(p.read_text()), f"Admission or added axiom in {p.name}"
    challenge = (PALOMAR / "Challenge.lean").read_text()
    assert len(re.findall(r"\bsorry\b", challenge)) == len(targets)
    assert "import RootOptimization" not in challenge
    solution = (PALOMAR / "Solution.lean").read_text()
    assert "import RootOptimization.Challenge" not in solution
    main_source = (ROOT / "lean/RootOptimization/Main.lean").read_text()
    assert "import RootOptimization.FiveBounds" in main_source
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF")

    import yaml
    metadata = yaml.safe_load((PALOMAR / "formalization.yaml").read_text())
    assert metadata["version"] == "v0.4"
    assert len(metadata["alignment"]["statements"]) == len(targets)
    assert metadata["status"]["sorry_count"] == 0
    schema_status = "not requested; use --schema for official JSON-schema validation"
    if args.schema:
        import jsonschema
        schema_path = args.schema.resolve()
        schema = json.loads(schema_path.read_text())
        if schema.get("title", "").endswith("(version dispatcher)"):
            schema = json.loads(schema_path.with_name("v0.4.schema.json").read_text())
        jsonschema.validate(metadata, schema)
        schema_status = "passed official v0.4 schema"

    hashes = {}
    for rel in ("docs/paper.tex", "docs/paper.pdf", "checks/results.json",
                "lean/palomar/RootOptimization/Challenge.lean",
                "lean/palomar/RootOptimization/Solution.lean"):
        hashes[rel] = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
    report = {"status": "passed", "targets": len(targets),
              "definition_and_statement_sync": "passed", "proof_source_admissions": 0,
              "custom_axiom_declarations": 0, "metadata_schema": schema_status,
              "paper_and_source_sha256": hashes,
              "lean_compilation": "not run", "kernel_axiom_audit": "not run",
              "comparator_nanoda": "not run", "external_submission": "not performed"}
    (ROOT / "checks/source_audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
