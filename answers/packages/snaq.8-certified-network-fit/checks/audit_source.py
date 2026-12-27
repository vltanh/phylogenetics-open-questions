#!/usr/bin/env python3
"""Check proof admissions, independent definitions and target signatures."""
from pathlib import Path
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def main():
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_palomar.py"), "--check"], check=True)
    proved = list((ROOT / "lean/NetworkFit").glob("*.lean"))
    proved.extend((ROOT / "lean/WholeGeneML").glob("*.lean"))
    proved.append(ROOT / "lean/palomar/NetworkFit/Solution.lean")
    for path in proved:
        source = path.read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", source):
            raise AssertionError(f"Disallowed declaration/token in proof source: {path}")
    challenge = (ROOT / "lean/palomar/NetworkFit/Challenge.lean").read_text()
    assert re.findall(r"^(?:public )?import (.+)$", challenge, re.M) == ["NetworkFit.GridDefs"]
    defs = (ROOT / "lean/NetworkFit/Defs.lean").read_text()
    assert re.findall(r"^(?:public )?import (.+)$", defs, re.M) == ["Mathlib"]
    assert not re.search(r"^(?:theorem|lemma) ", defs, re.M)
    grid = (ROOT / "lean/NetworkFit/GridDefs.lean").read_text()
    assert re.findall(r"^(?:public )?import (.+)$", grid, re.M) == ["NetworkFit.Defs", "WholeGeneML.Search"]
    for name in ("Core", "Coalescent", "Network", "Search"):
        text = (ROOT / "lean/WholeGeneML" / f"{name}.lean").read_text()
        assert not re.search(r"^(?:theorem|lemma) ", text, re.M)
    assert not re.search(r"^(?:theorem|lemma) ", grid, re.M)
    target_names = json.loads((ROOT / "lean/palomar/NetworkFit/comparator.json").read_text())["theorem_names"]
    assert len(re.findall(r"\bsorry\b", challenge)) == len(target_names)
    print(f"Source checks pass for {len(proved)} proof files and {len(target_names)} targets.")


if __name__ == "__main__":
    main()
