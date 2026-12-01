#!/usr/bin/env python3
"""Static source/package checks. This does not compile or verify Lean proof terms."""
from pathlib import Path
import importlib.util
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def strip_comments(text):
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"--[^\n]*", "", text)


def main():
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_targets.py"), "--check"], check=True)
    project = ROOT / "lean"
    solution = project / "palomar/LocusSymmetry/Solution.lean"
    files = sorted((project / "LocusSymmetry").glob("*.lean")) + [solution]
    for path in files:
        source = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", source), path
    challenge = project / "palomar/LocusSymmetry/Challenge.lean"
    config = json.loads((project / "palomar/LocusSymmetry/comparator.json").read_text())
    csource = strip_comments(challenge.read_text())
    assert re.findall(r"^import\s+(\S+)", csource, re.M) == ["Mathlib"]
    assert len(re.findall(r"\bsorry\b", csource)) == len(config["theorem_names"]) == 43
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    manifest = json.loads((project / "lake-manifest.json").read_text())
    mathlib = next(x for x in manifest["packages"] if x["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert mathlib["inputRev"] == "v4.37.0-rc1"
    # These imports are used only for metadata validation, not by the exact CLI.
    import yaml
    import jsonschema
    metadata = yaml.safe_load((project / "palomar/LocusSymmetry/formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
    jsonschema.validate(metadata, schema)
    assert metadata["status"]["verification_status"] == "source-reviewed-uncompiled"
    assert metadata["status"]["sorry_count"] == 0
    assert [x["lean"] for x in metadata["alignment"]["statements"]] == config["theorem_names"]
    audit = (project / "scripts/Audit.lean").read_text()
    expected = {"LocusSymmetry." + p.stem for p in (project / "LocusSymmetry").glob("*.lean")}
    expected.add("LocusSymmetry.Solution")
    assert set(re.findall(r"^import all (\S+)", audit, re.M)) == expected
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
    print(json.dumps({"proof_modules_including_solution": len(files),
                      "literal_targets": len(config["theorem_names"]),
                      "library_proof_holes": 0,
                      "challenge_only_intentional_holes": len(config["theorem_names"]),
                      "metadata_schema": "v0.4 valid",
                      "lean_compiled": False}, indent=2))


if __name__ == "__main__":
    main()
