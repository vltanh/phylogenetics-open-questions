#!/usr/bin/env python3
"""Static synchronization and hole audit. Does not invoke Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def header(text, name):
    match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b[\s\S]*? := by", text)
    assert match, name
    return match.group(0)


def run():
    defs = (LEAN / "PairRates/Defs.lean").read_text()
    main = (LEAN / "PairRates/Main.lean").read_text()
    challenge = (LEAN / "palomar/PairRates/Challenge.lean").read_text()
    solution = (LEAN / "palomar/PairRates/Solution.lean").read_text()
    targets = json.loads((ROOT / "checks/targets.json").read_text())
    comparator = json.loads((LEAN / "palomar/PairRates/comparator.json").read_text())
    assert challenge.startswith(defs)
    assert re.findall(r"^import (.*)$", challenge, re.M) == ["Mathlib"]
    for entry in targets:
        name = entry["name"]
        assert header(main, name) == header(challenge, name) == header(solution, name)
        assert "exact PairRates." + name in solution
    assert comparator["theorem_names"] == ["PairRatesChallenge." + x["name"] for x in targets]
    for path in [LEAN / "PairRates/Defs.lean", LEAN / "PairRates/Main.lean",
                 LEAN / "palomar/PairRates/Solution.lean"]:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", path.read_text()), path
    assert len(re.findall(r"^\s+sorry\s*$", challenge, re.M)) == len(targets)
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    return {"static_audit": "passed", "targets": len(targets),
            "definition_copy": "byte-identical", "lean_compiled": False}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
