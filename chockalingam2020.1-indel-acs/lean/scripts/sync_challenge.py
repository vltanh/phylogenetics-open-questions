#!/usr/bin/env python3
"""Generate/check independent Challenge and Solution statement copies.

This is a source-consistency check. It does not execute Lean or Comparator.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Edit", "cut_script", "cut_script s n hn"),
    ("Edit", "realizable_restrict", "realizable_restrict h hli hij hjr"),
    ("Edit", "realizable_length_bound", "realizable_length_bound h"),
    ("Compression", "candidate_anchored", "candidate_anchored a he"),
    ("Compression", "anchored_realizable", "anchored_realizable h"),
    ("Compression", "anchored_dominated", "anchored_dominated h"),
    ("Compression", "coverage_compression", "coverage_compression a k i j"),
    ("Compression", "covered_realizable", "covered_realizable h"),
    ("Compression", "exactProfile_eq_compressed", "exactProfile_eq_compressed a k i"),
    ("Compression", "family_exactProfile_eq_compressed", "family_exactProfile_eq_compressed anchors k i"),
    ("Sweep", "candidate_count", "candidate_count a k"),
    ("Sweep", "prefixEndpoint_zero", "prefixEndpoint_zero intervals"),
    ("Sweep", "prefixEndpoint_succ", "prefixEndpoint_succ intervals i"),
    ("Sweep", "interval_sweep", "interval_sweep intervals i"),
    ("Sweep", "compressed_sweep", "compressed_sweep a k i"),
    ("Sweep", "frontier_state_count", "frontier_state_count k"),
    ("Sweep", "mismatch_anchor_dominated",
     "mismatch_anchor_dominated a hbudget hsx hsy htx hty hleft hright hfirst hlast"),
    ("Sharp", "sharp_interval", "sharp_interval k i hi"),
    ("Sharp", "sharp_profile", "sharp_profile k i hi"),
    ("Sharp", "sharp_minimum_interval_count", "sharp_minimum_interval_count k intervals hvalid hcover"),
]


def outputs():
    defs = (ROOT / "IndelACS" / "Defs.lean").read_text()
    begin = "-- BEGIN SHARED DEFINITIONS\n"
    end = "-- END SHARED DEFINITIONS\n"
    shared = defs[defs.index(begin):defs.index(end) + len(end)]
    prefix = ("namespace IndelACSChallenge\n\nopen IndelACS\n\nnoncomputable section\n\n"
              "variable {α : Type*} [DecidableEq α] {x y : List α}\n\n")
    ending = "end\n\nend IndelACSChallenge\n"
    challenge = ("import Mathlib\n\nnamespace IndelACS\n\nnoncomputable section\n\n" + shared
                 + "\nend\n\nend IndelACS\n\n" + prefix)
    solution = "import IndelACS.Main\n\n" + prefix
    audit = "import IndelACS.Main\n\n"
    for module, name, call in TARGETS:
        source = (ROOT / "IndelACS" / (module + ".lean")).read_text()
        pattern = r"(?ms)^theorem " + re.escape(name) + r"\b.*? := by\n"
        match = re.search(pattern, source)
        if match is None:
            raise ValueError(f"Missing theorem header: {module}.{name}")
        header = match.group(0)
        challenge += header + "  sorry\n\n"
        solution += header + "  exact IndelACS." + call + "\n\n"
        audit += "#print axioms IndelACS." + name + "\n"
    comparator = {
        "challenge_module": "IndelACS.Challenge", "solution_module": "IndelACS.Solution",
        "theorem_names": ["IndelACSChallenge." + name for _, name, _ in TARGETS],
        "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {"palomar/IndelACS/Challenge.lean": challenge + ending,
            "palomar/IndelACS/Solution.lean": solution + ending,
            "palomar/IndelACS/comparator.json": json.dumps(comparator, indent=2) + "\n",
            "scripts/Audit.lean": audit}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for relative, expected in outputs().items():
        path = ROOT / relative
        if args.check:
            if not path.exists() or path.read_text() != expected:
                raise SystemExit(f"Stale generated file: {relative}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    print(f"PASS: shared definitions and {len(TARGETS)} target headers match source; Lean was not run")


if __name__ == "__main__":
    main()
