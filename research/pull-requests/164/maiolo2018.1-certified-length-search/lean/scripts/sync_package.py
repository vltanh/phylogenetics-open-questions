#!/usr/bin/env python3
"""Regenerate/check independent definitions and matching Palomar targets.

The Challenge imports only Mathlib; both environments use identically named
definitions. The Solution imports the actual proof library, never the Challenge.
This is a text audit. It does not replace elaboration or Comparator.
"""
import argparse
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
PAL = ROOT / "palomar/PIPLength"
BEGIN = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"


def shared(path):
    s = path.read_text()
    assert s.count(BEGIN) == s.count(END) == 1, path
    return s[s.index(BEGIN):s.index(END) + len(END)]


def header(module, name):
    s = (ROOT / f"PIPLength/{module}.lean").read_text()
    pattern = re.compile(r"^theorem " + re.escape(name) + r"\b(?P<rest>.*?) := by", re.M | re.S)
    match = pattern.search(s)
    if match is None:
        raise ValueError(f"No theorem header for {module}.{name}")
    target = name.replace(".", "_")
    return target, "theorem " + target + match.group("rest")


def render():
    targets = json.loads((ROOT / "scripts/targets.json").read_text())
    definitions = shared(ROOT / "PIPLength/Defs.lean")
    if (ROOT / "PIPLength/AggregationDefs.lean").exists():
        definitions += "\n" + shared(ROOT / "PIPLength/AggregationDefs.lean")
    challenge = "import Mathlib\n\n" + definitions + "\n"
    challenge += "namespace PIPLengthChallenge\nopen PIPLength\nnoncomputable section\n\n"
    solution = "import PIPLength.Main\n\nnamespace PIPLengthChallenge\nopen PIPLength\nnoncomputable section\n\n"
    names, audit = [], ["import PIPLength.Main", "", "-- Prepared for later execution; not executed during draft verification."]
    for module, name, source in targets:
        target, head = header(module, name)
        challenge += f"/-- {source}. -/\n{head} := by\n  sorry\n\n"
        solution += f"/-- {source}. -/\n{head} := by\n  apply PIPLength.{name} <;> assumption\n\n"
        names.append("PIPLengthChallenge." + target)
        audit.append("#print axioms PIPLength." + name)
    challenge += "end\nend PIPLengthChallenge\n"
    solution += "end\nend PIPLengthChallenge\n"
    comparator = {"challenge_module": "PIPLength.Challenge", "solution_module": "PIPLength.Solution",
                  "theorem_names": names, "definition_names": [],
                  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                  "enable_nanoda": True}
    return {PAL / "Challenge.lean": challenge, PAL / "Solution.lean": solution,
            PAL / "comparator.json": json.dumps(comparator, indent=2) + "\n",
            ROOT / "scripts/Audit.lean": "\n".join(audit) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, contents in render().items():
        if args.check:
            if not path.exists() or path.read_text() != contents:
                raise SystemExit(f"Out of sync: {path.relative_to(ROOT)}")
        else:
            path.write_text(contents)
    n = len(json.loads((ROOT / "scripts/targets.json").read_text()))
    print(f"PASS: independent definitions, {n} target signatures, comparator and prepared audit synchronize")


if __name__ == "__main__":
    main()
