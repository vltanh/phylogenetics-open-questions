#!/usr/bin/env python3
"""Synchronize the theorem-free Challenge and matching Solution.

--check is a source-integrity check, not a Lean or Comparator run.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "palomar/MissingSeparators"
TARGETS = {
    "piAdj_iff": "u v",
    "both_states_observed": "c b",
    "row_support_two": "r",
    "column_card": "n",
    "row_card": "n",
    "convex_star_completion": "n",
    "separation_iff": "S hs ht",
    "minimal_iff_choice": "S",
    "separator_family_card": "n",
    "family_sound": "S hS",
    "cutFin_card": "f",
    "matrix_injective": "",
    "piAdj_connected": "hn u v",
}


def expected():
    definitions = (ROOT / "MissingSeparators/Defs.lean").read_text()
    main = "\n".join((ROOT / ("MissingSeparators/" + name + ".lean")).read_text()
                     for name in ["Main", "Extras"])
    headers = {}
    for name in TARGETS:
        match = re.search(r"^theorem " + re.escape(name) + r"\b", main, re.M)
        assert match, name
        end = main.index(":= by", match.start())
        headers[name] = main[match.start():end].rstrip()
    preamble = "\nnamespace MissingSeparatorsChallenge\n\nopen MissingSeparators\n\nvariable {n : ℕ}\n\n"
    challenge = definitions + preamble
    solution = "import MissingSeparators.Extras\n" + preamble
    for name, args in TARGETS.items():
        challenge += headers[name] + " := by\n  sorry\n\n"
        application = "MissingSeparators." + name + (" " + args if args else "")
        solution += headers[name] + " := by\n  exact " + application + "\n\n"
    challenge += "end MissingSeparatorsChallenge\n"
    solution += "end MissingSeparatorsChallenge\n"
    config = {
        "challenge_module": "MissingSeparators.Challenge",
        "solution_module": "MissingSeparators.Solution",
        "theorem_names": ["MissingSeparatorsChallenge." + n for n in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import MissingSeparators.Extras\n\n" + "\n".join(
        "#print axioms MissingSeparators." + name for name in TARGETS) + "\n"
    return {
        PACKAGE / "Challenge.lean": challenge,
        PACKAGE / "Solution.lean": solution,
        PACKAGE / "comparator.json": json.dumps(config, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": audit,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in expected().items():
        if args.check:
            assert path.read_text() == content, f"out of sync: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    if args.check:
        for path in [*ROOT.glob("MissingSeparators/*.lean"), PACKAGE / "Solution.lean"]:
            clean = re.sub(r"/\-.*?\-/", "", path.read_text(), flags=re.S)
            clean = re.sub(r"--[^\n]*", "", clean)
            assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", clean), path
        print(f"PASS: copied definitions and {len(TARGETS)} target headers; no proof holes outside Challenge")
        print("Lean compilation, axiom audit, Comparator and NanoDa: NOT RUN")


if __name__ == "__main__":
    main()
