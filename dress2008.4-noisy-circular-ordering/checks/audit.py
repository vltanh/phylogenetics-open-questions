#!/usr/bin/env python3
"""Static source/metadata audit. Does not invoke Lean or claim kernel verification."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def without_comments(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif not depth and text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end == -1 else end
        elif depth:
            i += 1
        else:
            out.append(text[i])
            i += 1
    assert depth == 0
    return "".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path)
    args = parser.parse_args()
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_challenge_defs.py"), "--check"], check=True)
    config = json.loads((ROOT / "lean/palomar/NoisyOrder/comparator.json").read_text())
    count = len(config["theorem_names"])
    for path in sorted((ROOT / "lean").rglob("*.lean")):
        text = path.read_text()
        clean = without_comments(text)
        assert clean.lstrip().startswith("module\n"), path
        assert len(text.splitlines()) <= 10000, path
        if path.name == "Challenge.lean":
            assert len(text.splitlines()) <= 1000 and len(text.encode()) <= 100 * 1024
            assert re.findall(r"\bsorry\b", clean) == ["sorry"] * count
            assert re.findall(r"^(?:public )?import (.*)$", clean, re.M) == ["Mathlib"]
        else:
            assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", clean), path
    pins = json.loads((ROOT / "lean/lake-manifest.json").read_text())
    assert pins["name"] == "NoisyOrder"
    mathlib = next(p for p in pins["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    if args.schema:
        import yaml
        import jsonschema
        metadata = yaml.safe_load((ROOT / "lean/palomar/NoisyOrder/formalization.yaml").read_text())
        jsonschema.validate(metadata, json.loads(args.schema.read_text()))
        print("Official metadata schema validation passed.")
    print(f"Static audit passed: {count} targets, independent Challenge, no solution admissions, pinned dependencies.")
    print("Lean elaboration, kernel replay, axiom inspection, Comparator and NanoDa were not run.")


if __name__ == "__main__":
    main()
