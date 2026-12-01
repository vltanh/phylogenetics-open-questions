#!/usr/bin/env python3
"""Static guards and schema checks only; this script does not run Lean."""
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent


def main():
    subprocess.run([sys.executable, str(ROOT / "scripts/sync_package.py"), "--check"], check=True)
    subprocess.run([sys.executable, str(ROOT / "scripts/write_metadata.py"), "--check"], check=True)
    files = list((ROOT / "PIPLength").glob("*.lean")) + [ROOT / "palomar/PIPLength/Solution.lean"]
    forbidden = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b")
    for path in files:
        text = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
        text = re.sub(r"--[^\n]*", "", text)
        assert not forbidden.search(text), path
    challenge = (ROOT / "palomar/PIPLength/Challenge.lean").read_text()
    imports = re.findall(r"^import (.*)$", challenge, flags=re.M)
    assert imports == ["PIPLength.AggregationDefs"], imports
    for name in ("Defs.lean", "AggregationDefs.lean"):
        source = (ROOT / "PIPLength" / name).read_text()
        assert not re.search(r"^(?:private |protected )?(?:theorem|lemma|axiom) ", source, flags=re.M), name
    targets = json.loads((ROOT / "scripts/targets.json").read_text())
    assert len(re.findall(r"\bsorry\b", challenge)) == len(targets)
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    import yaml
    import jsonschema
    metadata = yaml.safe_load((ROOT / "palomar/PIPLength/formalization.yaml").read_text())
    jsonschema.validate(metadata, json.loads((ROOT / "scripts/formalization.schema.json").read_text()))
    target_names = json.loads((ROOT / "palomar/PIPLength/comparator.json").read_text())["theorem_names"]
    assert [x["lean"] for x in metadata["alignment"]["statements"]] == target_names
    print(f"PASS: {len(files)} proof/definition files have no admissions or custom axioms; "
          f"pins and official v0.4 metadata validate. This check is static.")


if __name__ == "__main__":
    main()
