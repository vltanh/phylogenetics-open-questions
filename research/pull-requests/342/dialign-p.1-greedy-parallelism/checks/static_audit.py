#!/usr/bin/env python3
"""Source/package checks only. Never invokes Lean, Lake, or a proof checker."""
import argparse
import hashlib
import json
import re
import runpy
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def strip_comments(text):
    # Nested block comments and line comments, sufficient for these source files.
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
    assert depth == 0, "unclosed block comment"
    return "".join(out)


def normalized(text):
    return " ".join(text.split())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--schema", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    interface = runpy.run_path(str(ROOT / "lean/scripts/sync_interfaces.py"))
    for path, expected in interface["outputs"]().items():
        assert path.read_text() == expected, str(path)
    main_text = (ROOT / "lean/GreedyAnchors/Main.lean").read_text()
    for name, _, header, _ in interface["TARGETS"]:
        match = re.search(r"\btheorem " + re.escape(name) + r"\s+(.*?)\s*:= by", main_text, re.S)
        assert match, name
        assert normalized(match.group(1)) == normalized(header), name
    proof_files = list((ROOT / "lean/GreedyAnchors").glob("*.lean")) + [
        ROOT / "lean/palomar/GreedyAnchors/Solution.lean"]
    for path in proof_files:
        code = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|sorryAx)\b", code), str(path)
        assert not re.search(r"^\s*(axiom|constant)\b", code, re.M), str(path)
    manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert manifest["name"] == "GreedyAnchors"
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert (ROOT / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    import yaml
    metadata = yaml.safe_load((ROOT / "lean/palomar/GreedyAnchors/formalization.yaml").read_text())
    assert metadata["version"] == "v0.4"
    assert {x["lean"] for x in metadata["alignment"]["statements"]} == {
        "GreedyAnchorsChallenge." + row[0] for row in interface["TARGETS"]}
    if args.schema:
        import jsonschema
        jsonschema.validate(metadata, json.loads(args.schema.read_text()))
    result = dict(status="PASS", targets=len(interface["TARGETS"]),
                  metadata_schema_validated=bool(args.schema),
                  proof_files_checked=len(proof_files),
                  definitions_sha256=hashlib.sha256(
                      (ROOT / "lean/GreedyAnchors/Defs.lean").read_bytes()).hexdigest(),
                  lean_compiled=False, comparator_run=False, nanoda_run=False)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
