#!/usr/bin/env python3
"""Static proof/package checks only: no Lean, kernel, or Comparator invocation."""
from pathlib import Path
import importlib.util
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def without_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0
    return "".join(out)


def main():
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_targets.py"), "--check"], check=True)
    lean = ROOT / "lean"
    proof_files = sorted((lean / "BoundedDup").glob("*.lean")) + [lean / "palomar/BoundedDup/Solution.lean"]
    forbidden = re.compile(r"\b(?:sorry|admit|axiom|sorryAx|unsafe)\b")
    theorems = 0
    for p in proof_files:
        text = without_comments(p.read_text())
        assert not forbidden.search(text), f"admission/axiom marker in {p}"
        theorems += len(re.findall(r"\btheorem\s+", text))
    challenge = without_comments((lean / "palomar/BoundedDup/Challenge.lean").read_text())
    assert re.findall(r"^import\s+(.*)$", challenge, re.M) == ["Mathlib"]
    assert len(re.findall(r"\bsorry\b", challenge)) == 25
    assert "Challenge" not in (lean / "palomar/BoundedDup/Solution.lean").read_text().split("namespace")[0]
    assert (lean / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((lean / "lake-manifest.json").read_text())
    mathlib = next(x for x in manifest["packages"] if x["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    import yaml
    import jsonschema
    metadata = yaml.safe_load((lean / "palomar/BoundedDup/formalization.yaml").read_text())
    schema = json.loads((ROOT / "submission/formalization-v0.4.schema.json").read_text())
    jsonschema.validate(metadata, schema)
    assert "axioms" not in metadata.get("status", {})
    assert all("axioms" not in item for item in metadata.get("status", {}).get("main_results", []))
    # Every new numbered mathematical statement has a declared correspondence.
    paper = (ROOT / "docs/paper.tex").read_text()
    targets = json.loads((lean / "scripts/targets.json").read_text())
    for item in targets:
        assert item["name"].replace("_", "\\_") in paper, item["name"]
    report = {"status": "pass", "palomar_targets": len(targets),
              "proof_theorems_including_solution": theorems,
              "proof_files_checked": len(proof_files), "challenge_holes": 25,
              "metadata_schema": "official v0.4", "lean_compiled": False,
              "kernel_checked": False, "comparator_run": False,
              "axioms_extracted": False}
    (ROOT / "checks/static_report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
