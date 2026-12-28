#!/usr/bin/env python3
"""Generate/check independent Challenge definitions and exact theorem interfaces.

Only Challenge proof placeholders use `sorry`. Solution imports the proof library.
This is a source synchronization check, not Lean elaboration or kernel verification.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "palomar/Steppingstone"
TARGETS = [
    ("Tail", "logCost_bounds", "hδ y"),
    ("Tail", "minimum_tail_identity", "ν m"),
    ("Tail", "finite_log_bias_iff_tail", "ν m hδ"),
    ("Tail", "integrable_loss_at_positive_temperature", "ν hβ"),
    ("Tail", "positive_temperature_finite", "ν m hβ hδ"),
    ("Tail", "whole_ladder_finite_iff", "ν m hδ₀ β δ samples hβ hδ"),
    ("Finite", "finiteGap_nonneg", "m hq₀ hq₁ hlo hhi"),
    ("Finite", "prior_stage_lower_bound", "m hδ hR"),
    ("Finite", "pathGap_eq_bias", "β R steps"),
    ("Finite", "ladder_lower_bound", "m rest hδ hR"),
    ("Finite", "no_uniform_finite_ladder", "m rest hδ B"),
    ("Quartet", "quartet_likelihood_formula", "t"),
    ("Quartet", "quartet_reference_value", ""),
    ("Quartet", "quartet_inverse", "hz₀ hz₁"),
    ("Quartet", "quartet_at_R", "hR"),
    ("Quartet", "quartet_unbounded_bias", "m rest hδ _hsteps _hsum B"),
]


def generated():
    text = (ROOT / "Steppingstone/Defs.lean").read_text()
    begin = text.index("-- BEGIN SHARED DEFINITIONS\n")
    end = text.index("-- END SHARED DEFINITIONS\n") + len("-- END SHARED DEFINITIONS\n")
    defs = text[begin:end]
    imports = "open scoped BigOperators ENNReal NNReal\nopen MeasureTheory Set\n\nnamespace SteppingstoneChallenge\nopen Steppingstone\n\n"
    mathlib_imports = "".join(line + "\n" for line in text.splitlines() if line.startswith("import Mathlib."))
    challenge = mathlib_imports + "\n" + defs + "\n" + imports
    solution = "import Steppingstone.Main\n\n" + imports
    audit = "import Steppingstone.Main\nimport Steppingstone.Solution\n\n"
    for module, name, args in TARGETS:
        source = (ROOT / "Steppingstone" / (module + ".lean")).read_text()
        match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b[\s\S]*? := by", source)
        if match is None:
            raise ValueError("missing source theorem " + name)
        header = match.group(0)
        challenge += header + "\n  sorry\n\n"
        solution += header + "\n  exact Steppingstone." + name + (" " + args if args else "") + "\n\n"
        audit += "#print axioms SteppingstoneChallenge." + name + "\n"
    challenge += "end SteppingstoneChallenge\n"
    solution += "end SteppingstoneChallenge\n"
    config = {
        "challenge_module": "Steppingstone.Challenge",
        "solution_module": "Steppingstone.Solution",
        "theorem_names": ["SteppingstoneChallenge." + t[1] for t in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {OUT / "Challenge.lean": challenge, OUT / "Solution.lean": solution,
            OUT / "comparator.json": json.dumps(config, indent=2) + "\n",
            ROOT / "scripts/Audit.lean": audit}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in generated().items():
        if args.check:
            if not path.exists() or path.read_text() != content:
                raise SystemExit("stale generated file: " + str(path.relative_to(ROOT)))
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    for path in list((ROOT / "Steppingstone").glob("*.lean")) + [OUT / "Solution.lean"]:
        text = path.read_text()
        text = re.sub(r"/\*[\s\S]*?\*/", "", text)
        text = re.sub(r"--[^\n]*", "", text)
        bad = re.search(r"\b(sorry|admit|axiom|native_decide)\b", text)
        if bad:
            raise SystemExit("forbidden proof token " + bad.group(0) + " in " + str(path))
    print(f"{'checked' if args.check else 'generated'}: shared definitions, {len(TARGETS)} identical theorem interfaces, proof-source token audit")


if __name__ == "__main__":
    main()
