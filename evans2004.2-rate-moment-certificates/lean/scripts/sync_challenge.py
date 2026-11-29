#!/usr/bin/env python3
"""Synchronize independent statements/definitions; --check never changes files."""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Bounds", "correlation_upper", "μ hM h2 ht"),
    ("Bounds", "correlation_upper_strict", "μ hp hM h2 ht"),
    ("Main", "attainable_iff", "hM"),
    ("Main", "positive_attainable_iff", "hM ht"),
    ("Main", "moment_one_iff", ""),
    ("Main", "length_region_iff", "hM hc hc1"),
    ("Main", "noisy_attainable_iff", "hM hε"),
    ("Main", "attainable_mono", "hMN h"),
    ("Bounds", "inverse_error_bound", "μ hM h2 hs ht"),
    ("Main", "optimal_local_condition", "hM hT"),
    ("Main", "inverse_error_with_law_mismatch", "μ ν hM h2 hs ht hlaw hobs"),
    ("Main", "binary_contrast_valid", "μ ht"),
    ("Main", "arbitrarily_close_readouts", "hε"),
]


def files():
    definitions = (ROOT / "RateMoment/Defs.lean").read_text()
    shared = definitions[definitions.index("-- BEGIN SHARED DEFINITIONS"):
                         definitions.index("-- END SHARED DEFINITIONS") + len("-- END SHARED DEFINITIONS")]
    challenge = "import Mathlib\n\nnoncomputable section\nopen scoped BigOperators\nopen Set\n\n" + shared + "\n\n"
    solution = "import RateMoment.Main\n\nnoncomputable section\nopen scoped BigOperators\nopen Set\n\n"
    common = "namespace RateMomentChallenge\n\nopen RateMoment\n\nvariable {ι κ : Type*} [Fintype ι] [Fintype κ]\n\n"
    challenge += common
    solution += common
    for module, name, args in TARGETS:
        src = (ROOT / f"RateMoment/{module}.lean").read_text()
        match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b[\s\S]*? := by", src)
        if not match:
            raise ValueError(f"cannot locate complete header for {name}")
        header = match.group(0)
        challenge += header + "\n  sorry\n\n"
        solution += header + f"\n  exact RateMoment.{name} {args}".rstrip() + "\n\n"
    challenge += "end RateMomentChallenge\n"
    solution += "end RateMomentChallenge\n"
    comparator = {
        "challenge_module": "RateMoment.Challenge",
        "solution_module": "RateMoment.Solution",
        "theorem_names": ["RateMomentChallenge." + x[1] for x in TARGETS],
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
    folder = ROOT / "palomar/RateMoment"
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
