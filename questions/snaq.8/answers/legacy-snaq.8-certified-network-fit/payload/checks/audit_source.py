#!/usr/bin/env python3
"""Static source audit only: does not replace elaboration or a kernel axiom audit."""
from pathlib import Path
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def main():
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_palomar.py"), "--check"], check=True)
    proved = list((ROOT / "lean/NetworkFit").glob("*.lean"))
    proved.append(ROOT / "lean/palomar/NetworkFit/Solution.lean")
    for path in proved:
        source = path.read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", source):
            raise AssertionError(f"Disallowed declaration/token in proof source: {path}")
    challenge = (ROOT / "lean/palomar/NetworkFit/Challenge.lean").read_text()
    assert re.findall(r"^import (.+)$", challenge, re.M) == ["Mathlib"]
    target_names = json.loads((ROOT / "lean/palomar/NetworkFit/comparator.json").read_text())["theorem_names"]
    assert len(re.findall(r"\bsorry\b", challenge)) == len(target_names)
    print(f"PASS: {len(proved)} proof-source files; no admissions or custom axioms. Compilation not performed.")


if __name__ == "__main__":
    main()
