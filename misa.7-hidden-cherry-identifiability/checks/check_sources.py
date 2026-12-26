#!/usr/bin/env python3
"""Source integrity checks. These are not a Lean build or kernel verification."""
from __future__ import annotations

import argparse
import importlib.util
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def uncomment(text: str) -> str:
    # Project comments are not nested. Do not count prose mentioning proof holes.
    text = re.sub(r"/\-[\s\S]*?\-/", "", text)
    return re.sub(r"--[^\n]*", "", text)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path, help="optional local v0.4.schema.json")
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("sync_challenge", ROOT / "lean/scripts/sync_challenge.py")
    assert spec and spec.loader
    sync = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync)
    generated = sync.outputs()
    for path, expected in generated.items():
        assert path.read_text() == expected, f"stale generated file: {path}"
    lean = ROOT / "lean"
    library = sorted((lean / "MisaCherry").glob("*.lean"))
    solution = lean / "palomar/MisaCherry/Solution.lean"
    for path in library + [solution]:
        clean = uncomment(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", clean), path
    challenge = lean / "palomar/MisaCherry/Challenge.lean"
    text = challenge.read_text()
    assert re.findall(r"^import (.+)$", text, re.M) == ["Mathlib"]
    assert len(re.findall(r"\bsorry\b", uncomment(text))) == len(sync.TARGETS)
    assert not re.search(r"\b(sorry|admit|axiom)\b", uncomment(sync.shared_definitions()))
    comparator = json.loads((lean / "palomar/MisaCherry/comparator.json").read_text())
    assert comparator["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert comparator["enable_nanoda"] is True
    audit = (lean / "scripts/Audit.lean").read_text()
    imports = set(re.findall(r"^import all (.+)$", audit, re.M))
    expected = {f"MisaCherry.{p.stem}" for p in library} | {"MisaCherry.Solution"}
    assert imports == expected, (imports, expected)
    assert "throwError" in audit and "collectAxioms" in audit
    assert "leanprover/lean4:v4.37.0-rc1" == (lean / "lean-toolchain").read_text().strip()
    manifest = json.loads((lean / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert manifest["name"] == "MisaCherry"
    print(f"PASS: {len(sync.TARGETS)} identical targets; independent definitions; no library/Solution holes;")
    print("      complete enforcing audit imports; pinned Lean/Mathlib; comparator allowlist.")
    if args.schema:
        import jsonschema
        import yaml
        data = yaml.safe_load((lean / "palomar/MisaCherry/formalization.yaml").read_text())
        schema = json.loads(args.schema.read_text())
        jsonschema.Draft7Validator(schema).validate(data)
        aligned = {x["lean"] for x in data["alignment"]["statements"]}
        assert aligned == set(comparator["theorem_names"])
        print("PASS: v0.4 metadata schema and complete target alignment.")
    print("Lean elaboration, kernel checks, axiom-audit execution, and Palomar execution: NOT RUN.")


if __name__ == "__main__":
    main()
