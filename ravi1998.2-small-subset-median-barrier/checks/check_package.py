#!/usr/bin/env python3
"""Static consistency checks for the source-reviewed, uncompiled Lean draft."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar" / "MedianBarrier"


def strip_comments(text: str) -> str:
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0
    return "".join(out)


def signatures(text: str) -> dict[str, str]:
    clean = strip_comments(text)
    return {m[1]: " ".join(m[2].split()) for m in
            re.finditer(r"(?ms)^(?:theorem|lemma)\s+(\w+)(.*?)\s*:=", clean)}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--schema", type=Path)
    args = parser.parse_args()
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    cs, ss = signatures(challenge), signatures(solution)
    assert cs == ss and len(cs) == 14
    library_signatures = {}
    for source in (LEAN / "MedianBarrier").glob("*.lean"):
        library_signatures.update(signatures(source.read_text()))
    assert cs == {name: library_signatures[name] for name in cs}
    assert re.findall(r"(?m)^import (.+)$", challenge) == ["MedianBarrier.Defs"]
    assert re.findall(r"(?m)^import (.+)$", solution) == ["MedianBarrier.Main"]
    assert "Challenge" not in strip_comments(solution).replace("MedianBarrierChallenge", "")
    defs = strip_comments((LEAN / "MedianBarrier" / "Defs.lean").read_text())
    assert re.findall(r"(?m)^import (.+)$", defs) == ["Mathlib"]
    assert not re.search(r"(?m)^(theorem|lemma|axiom)\b", defs)
    checked = []
    for source in sorted(LEAN.rglob("*.lean")):
        if source.name == "Challenge.lean":
            continue
        code = strip_comments(source.read_text())
        assert not re.search(r"\b(sorry|admit|axiom)\b", code), source
        assert not re.search(r"(?m)^import MedianBarrier\.Challenge", code), source
        checked.append(str(source.relative_to(ROOT)))
    comparator = json.loads((PAL / "comparator.json").read_text())
    assert comparator["theorem_names"] == [f"MedianBarrierChallenge.{n}" for n in cs]
    assert comparator["challenge_module"] == "MedianBarrier.Challenge"
    assert comparator["solution_module"] == "MedianBarrier.Solution"
    assert comparator["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert comparator["enable_nanoda"] is True
    lake = tomllib.loads((LEAN / "lakefile.toml").read_text())
    assert lake["require"][0]["rev"] == "v4.37.0-rc1"
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert manifest["name"] == "MedianBarrier"
    assert next(p for p in manifest["packages"] if p["name"] == "mathlib")["inputRev"] == "v4.37.0-rc1"
    # The v0.4 YAML metadata is deliberately emitted as JSON, a YAML subset.
    metadata = json.loads((PAL / "formalization.yaml").read_text())
    assert "axioms" not in metadata["status"]
    assert all(x["status"] == "source-reviewed-uncompiled" for x in metadata["alignment"]["statements"])
    assert [x["lean"] for x in metadata["alignment"]["statements"]] == comparator["theorem_names"]
    schema_checked = False
    if args.schema:
        import jsonschema
        jsonschema.validate(metadata, json.loads(args.schema.read_text()))
        schema_checked = True
    result = {
        "matching_independent_targets": len(cs),
        "library_target_signatures_match": True,
        "theorem_names": list(cs),
        "shared_theorem_free_definitions": True,
        "solution_sources_checked": checked,
        "solution_placeholders_found": 0,
        "challenge_placeholders": len(re.findall(r"\bsorry\b", strip_comments(challenge))),
        "lean_mathlib_pin": "v4.37.0-rc1",
        "official_metadata_schema_checked": schema_checked,
        "lean_compiled": False,
        "axiom_audit_run": False,
        "palomar_comparator_run": False,
        "nanoda_run": False,
    }
    (ROOT / "checks" / "package_checks.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
