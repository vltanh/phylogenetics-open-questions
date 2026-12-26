#!/usr/bin/env python3
"""Synchronize actual source signatures. This is a text audit, not Lean checking."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Words", "runs_stutter", "color x prefix suffix"),
    ("Words", "runs_change_le", "color x y prefix suffix"),
    ("Collapse", "word_collapse_exact", "word color hne"),
    ("Quartet", "quartet_flip_lower_bound", "h different"),
    ("Accounting", "elrf_certificate", "hs hc different"),
    ("Accounting", "lrf_certificate", "hs hc"),
    ("Words", "alternating_barrier", "n color"),
    ("Words", "alternating_cost", "n color hn"),
    ("Accounting", "common_star_upper", "m i j zero one hm hi hj hib hjb hcounts"),
    ("Accounting", "elrf_diameter_arithmetic", "n hn"),
    ("Accounting", "lrf_diameter_arithmetic", "n hn"),
]


def contents(solution):
    lines = ["import LabeledRF.Main" if solution else "import LabeledRF.Defs", "",
             "/- Source-reviewed draft, not compiled. See docs/ALIGNMENT.md. -/",
             "namespace LabeledRFChallenge", "open LabeledRF", ""]
    for module, name, arguments in TARGETS:
        text = (ROOT / "LabeledRF" / (module + ".lean")).read_text()
        match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b([\s\S]*?) := by", text)
        assert match, (module, name)
        signature = "theorem " + name + match.group(1)
        proof = "  exact LabeledRF." + name + " " + arguments if solution else "  sorry"
        lines.extend([signature + " := by", proof, ""])
    lines.append("end LabeledRFChallenge\n")
    return "\n".join(lines)


def main(check=False):
    folder = ROOT / "palomar" / "LabeledRF"
    for name, solution in (("Challenge", False), ("Solution", True)):
        path = folder / (name + ".lean")
        desired = contents(solution)
        if check:
            assert path.read_text() == desired, path
        else:
            path.write_text(desired)
    comparator = {"challenge_module": "LabeledRF.Challenge",
                  "solution_module": "LabeledRF.Solution",
                  "theorem_names": ["LabeledRFChallenge." + t[1] for t in TARGETS],
                  "definition_names": [],
                  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                  "enable_nanoda": True}
    desired = json.dumps(comparator, indent=2) + "\n"
    path = folder / "comparator.json"
    if check:
        assert path.read_text() == desired
    else:
        path.write_text(desired)
    print("11 Challenge/Solution source signatures match; no Lean compilation performed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    main(parser.parse_args().check)
