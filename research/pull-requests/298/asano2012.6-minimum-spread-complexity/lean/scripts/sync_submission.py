#!/usr/bin/env python3
"""Generate independent, definition-identical Challenge/Solution source.

No Lean compiler is invoked. --check compares exact generated source and target
inventories; this is a source consistency check, not a kernel check.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "palomar/MinimumSpread"
MODULES = ["Defs", "Runs", "Incidence", "Main"]


def interior(text):
    start = text.index("namespace MinimumSpread") + len("namespace MinimumSpread")
    end = text.rindex("end MinimumSpread")
    return text[start:end].strip() + "\n"


def canonical():
    defs = interior((ROOT / "MinimumSpread/Defs.lean").read_text())
    sections = [interior((ROOT / f"MinimumSpread/{m}.lean").read_text()) for m in MODULES[1:]]
    # Each section has different local variable instances. Preserve them in
    # explicit sections, avoiding accidental scope widening when concatenating.
    solution = "import Mathlib\n\nnamespace MinimumSpreadChallenge\n\n" + defs
    theorem_headers = []
    for index, text in enumerate(sections):
        solution += f"\nsection Part{index}\n\n{text}\nend Part{index}\n"
        variable_prefix = text[:text.index("theorem ")]
        headers = []
        for match in re.finditer(r"^theorem\s+(\w+)\b", text, re.M):
            end = text.index(":= by", match.start())
            headers.append((match.group(1), text[match.start():end].rstrip()))
        theorem_headers.append((index, variable_prefix, headers))
    solution += "\nend MinimumSpreadChallenge\n"
    challenge = "import Mathlib\n\nnamespace MinimumSpreadChallenge\n\n" + defs
    names = []
    for index, variables, headers in theorem_headers:
        challenge += f"\nsection Part{index}\n\n" + variables
        for name, header in headers:
            names.append("MinimumSpreadChallenge." + name)
            challenge += header + " := by\n  sorry\n\n"
        challenge += f"end Part{index}\n"
    challenge += "\nend MinimumSpreadChallenge\n"
    config = {"challenge_module": "MinimumSpread.Challenge",
              "solution_module": "MinimumSpread.Solution", "theorem_names": names,
              "definition_names": [],
              "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
              "enable_nanoda": True}
    return {"Challenge.lean": challenge, "Solution.lean": solution,
            "comparator.json": json.dumps(config, indent=2) + "\n"}, names


def main():
    p = argparse.ArgumentParser(); p.add_argument("--check", action="store_true")
    args = p.parse_args()
    files, names = canonical()
    for name, value in files.items():
        path = OUT / name
        if args.check:
            assert path.read_text() == value, f"out-of-sync {path}"
        else:
            path.write_text(value)
    for module in MODULES:
        text = (ROOT / f"MinimumSpread/{module}.lean").read_text()
        assert not re.search(r"\b(sorry|admit|axiom)\b", text), module
    assert not re.search(r"\b(sorry|admit|axiom)\b", files["Solution.lean"])
    print(json.dumps({"status": "passed", "targets": len(names),
                      "check": "exact source replay and synchronized theorem statements",
                      "lean_compiled": False}, indent=2))


if __name__ == "__main__":
    main()
