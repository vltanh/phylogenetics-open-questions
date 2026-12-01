#!/usr/bin/env python3
"""Generate independent copied definitions and identical theorem headers."""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Moments", "generator_first_second", "α n"),
    ("Moments", "moment_curve_solution", "c ht"),
    ("Moments", "variance_from_second", "α m v t"),
    ("Moments", "moment_flow_composition", "α m v s t"),
    ("Moments", "fork_covariance", "μ A X Y a b hA hA2 hX hY hXY"),
    ("Main", "invariant_preserved", "hα m v t"),
    ("Main", "ancestor_mean_inverse", "hα hm C"),
    ("Main", "positive_immigration_pair", "hα p"),
    ("Main", "zero_immigration_pair", "p hm"),
    ("Main", "empty_zero_immigration", "p hm hv"),
    ("Main", "immigration_calibration", "hα hmi hmj hne"),
    ("Main", "ancestor_separation", "hα ha hb"),
    ("Main", "ancestor_error_bound", "hα ha hb C D"),
    ("Main", "distance_error_bound", "hα ha hb C D mi mj ni nj"),
    ("Main", "ancestor_order", "hα ha hb C"),
]


def files():
    definitions = (ROOT / "CriticalTKF/Defs.lean").read_text()
    shared = definitions[definitions.index("-- BEGIN SHARED DEFINITIONS"):
                         definitions.index("-- END SHARED DEFINITIONS") + len("-- END SHARED DEFINITIONS")]
    prefix = "\n\nnoncomputable section\nopen Set MeasureTheory\n\n"
    challenge = "import Mathlib" + prefix + shared + "\n\n"
    solution = "import CriticalTKF.Main" + prefix
    common = "namespace CriticalTKFChallenge\n\nopen CriticalTKF\n\n"
    challenge += common
    solution += common
    for module, name, args in TARGETS:
        src = (ROOT / f"CriticalTKF/{module}.lean").read_text()
        match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b[\s\S]*? := by", src)
        if not match:
            raise ValueError(f"cannot locate header: {name}")
        header = match.group(0)
        challenge += header + "\n  sorry\n\n"
        solution += header + f"\n  exact CriticalTKF.{name} {args}\n\n"
    challenge += "end CriticalTKFChallenge\n"
    solution += "end CriticalTKFChallenge\n"
    comparator = {
        "challenge_module": "CriticalTKF.Challenge",
        "solution_module": "CriticalTKF.Solution",
        "theorem_names": ["CriticalTKFChallenge." + x[1] for x in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {"Challenge.lean": challenge, "Solution.lean": solution,
            "comparator.json": json.dumps(comparator, indent=2) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    folder = ROOT / "palomar/CriticalTKF"
    folder.mkdir(parents=True, exist_ok=True)
    for name, content in files().items():
        p = folder / name
        if args.check:
            if not p.exists() or p.read_text() != content:
                raise SystemExit(f"definition/statement synchronization failed: {p}")
        else:
            p.write_text(content)
    print(f"{'checked' if args.check else 'wrote'} {len(TARGETS)} independent targets")


if __name__ == "__main__":
    main()
