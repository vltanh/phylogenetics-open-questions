#!/usr/bin/env python3
"""Check source structure and metadata; this is not a Lean compiler."""
import argparse
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def stripped(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path, help="official v0.4 JSON schema, already downloaded")
    args = parser.parse_args()
    subprocess.run(["python3", str(ROOT / "lean/scripts/sync_challenge_defs.py"), "--check"], check=True)
    implementation = list((ROOT / "lean/MinRSIE").glob("*.lean"))
    implementation.append(ROOT / "lean/palomar/MinRSIE/Solution.lean")
    for path in implementation:
        assert not re.search(r"\b(sorry|admit|axiom)\b", stripped(path.read_text())), path
    challenge = ROOT / "lean/palomar/MinRSIE/Challenge.lean"
    assert len(re.findall(r"\bsorry\b", stripped(challenge.read_text()))) == 9
    cfg = json.loads((ROOT / "lean/palomar/MinRSIE/comparator.json").read_text())
    names = re.findall(r"\btheorem\s+(\w+)", challenge.read_text())
    assert cfg["theorem_names"] == ["MinRSIEChallenge." + name for name in names]
    assert set(cfg["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    assert (ROOT / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
    assert manifest["name"] == "MinRSIE"
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    results = json.loads((ROOT / "checks/results.json").read_text())
    assert results["status"] == "passed"
    assert results["lean_compilation"].startswith("not run")
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
    assert (ROOT / "LICENSE").is_file()
    schema_status = "not requested"
    if args.schema:
        import yaml
        import jsonschema
        metadata = yaml.safe_load((ROOT / "lean/palomar/MinRSIE/formalization.yaml").read_text())
        jsonschema.validate(metadata, json.loads(args.schema.read_text()))
        schema_status = "passed"
    print(json.dumps({"source_structure": "passed", "palomar_targets": len(names),
                      "metadata_schema": schema_status,
                      "lean_compilation": "not run", "comparator": "not run"}, indent=2))


if __name__ == "__main__":
    main()
