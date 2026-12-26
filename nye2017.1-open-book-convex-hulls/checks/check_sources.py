#!/usr/bin/env python3
"""Static consistency checks; deliberately does not invoke Lean."""
import json
import re
import subprocess
import sys
from pathlib import Path

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def uncomment(text):
    """Strip nested Lean block comments and line comments for token scans."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif not depth and text.startswith("--", i):
            i = text.find("\n", i)
            if i < 0:
                break
        else:
            if not depth:
                out.append(text[i])
            i += 1
    assert depth == 0, "Unclosed Lean comment"
    return "".join(out)


def main():
    subprocess.run([sys.executable, str(LEAN / "scripts/sync_palomar.py"), "--check"], check=True)
    sys.path.insert(0, str(LEAN / "scripts"))
    from sync_palomar import TARGETS
    project = LEAN / "palomar/OpenBookHull"
    files = sorted((LEAN / "OpenBookHull").glob("*.lean")) + [project / "Solution.lean"]
    for path in files:
        code = uncomment(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", code), path
    for name in ("Challenge", "Solution"):
        code = uncomment((project / f"{name}.lean").read_text())
        assert re.findall(r"^import\s+(.+)$", code, re.M) == ["Mathlib"]
    challenge = uncomment((project / "Challenge.lean").read_text())
    assert len(re.findall(r"\bsorry\b", challenge)) == len(TARGETS)
    metadata = yaml.safe_load((project / "formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/palomar-v0.4.schema.json").read_text())
    jsonschema.validate(metadata, schema)
    expected = ["OpenBookHullChallenge." + name for name in TARGETS]
    config = json.loads((project / "comparator.json").read_text())
    assert config["theorem_names"] == expected
    assert [s["lean"] for s in metadata["alignment"]["statements"]] == expected
    assert [s["declaration"] for s in metadata["status"]["main_results"]] == expected
    assert "uncompiled" in metadata["status"]["scope"].lower()
    assert metadata["status"]["sorry_count"] == 0
    assert metadata["project"]["license"] == "Apache-2.0"
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert manifest["name"] == "OpenBookHull"
    question = json.loads((ROOT / "docs/QUESTION.json").read_text())
    assert "nye2017.1" in question.values()
    print(f"Static checks passed: {len(files)} proof files, {len(TARGETS)} targets, independent imports, metadata v0.4, exact pins.")
    print("Lean was not compiled or executed; source checks do not imply kernel acceptance.")


if __name__ == "__main__":
    main()
