#!/usr/bin/env python3
"""Source-only package checks; never claims Lean elaboration or kernel checks."""
from pathlib import Path
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent


def strip_comments(text):
    # Nested Lean block comments are permitted.
    out = []
    i = depth = 0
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
    assert depth == 0, "unclosed Lean comment"
    return "".join(out)


def main():
    subprocess.run([sys.executable, str(ROOT / "scripts/sync_package.py"), "--check"], check=True)
    source_files = list((ROOT / "TopologicalKelly").glob("*.lean"))
    source_files.append(ROOT / "palomar/TopologicalKelly/Solution.lean")
    for path in source_files:
        clean = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom)\b", clean), path
    config = json.loads((ROOT / "palomar/TopologicalKelly/comparator.json").read_text())
    challenge = strip_comments((ROOT / "palomar/TopologicalKelly/Challenge.lean").read_text())
    assert len(re.findall(r"\bsorry\b", challenge)) == len(config["theorem_names"])
    assert (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    print(f"source checks passed: {len(source_files)} proof/library files; "
          f"{len(config['theorem_names'])} targets; no Lean compilation performed")


if __name__ == "__main__":
    main()
