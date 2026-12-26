#!/usr/bin/env python3
"""Generate or compare literal Palomar targets; this does not invoke Lean."""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Laws", "profile_isLaw", "p K hp hK", "Proposition 1: profile normalization"),
    ("Laws", "tensor_isLaw", "p hp", "Proposition 1: product normalization"),
    ("Laws", "assembled_isLaw", "p S hp hS", "Proposition 1: output normalization"),
    ("Laws", "direct_eq_assembled", "p K S b", "Proposition 1: exact composition"),
    ("Sensitivity", "tv_bounds", "p q hp hq", "Lemma 2: range"),
    ("Sensitivity", "tv_eq_half_l1", "p q hp hq", "Lemma 2: half-L1 identity"),
    ("Sensitivity", "test_gap_le_tv", "p q h hp hq hh", "Lemma 2: bounded tests"),
    ("Sensitivity", "tensor_overlap_lower", "p q hp hq", "Theorem 3: product overlap"),
    ("Sensitivity", "product_sensitivity", "p q h hp hq hh", "Theorem 3: support sensitivity"),
    ("Sensitivity", "radius_sensitivity", "p q h ε hp hq hh hε0 hε1 hδ", "Corollary 4: supplied radii"),
    ("Sensitivity", "support_interval", "p q h ε hp hq hh hε0 hε1 hδ", "Corollary 4: clipped interval"),
    ("Sharpness", "offZero_bounded", "", "Theorem 5: bounded attaining test"),
    ("Sharpness", "product_bound_sharp", "d h0 h1", "Theorem 5: prescribed errors and attainment"),
]


def signature(module: str, name: str) -> str:
    source = (LEAN / "HeterogeneousBootstrap" / f"{module}.lean").read_text()
    match = re.search(rf"(?m)^theorem {name}\b[\s\S]*?(?= := by)", source)
    if match is None:
        raise ValueError(f"Missing source signature: {name}")
    return match.group()


def outputs() -> dict[Path, str]:
    source = (LEAN / "HeterogeneousBootstrap/Defs.lean").read_text()
    defs = source.split("-- BEGIN CANONICAL DEFINITIONS\n", 1)[1].split(
        "-- END CANONICAL DEFINITIONS", 1
    )[0].strip()
    prelude = "noncomputable section\nattribute [local instance] Classical.dec\nopen scoped BigOperators\n\nnamespace HeterogeneousBootstrapChallenge\n\n"
    challenge = "import Mathlib\n\n/-! Independent statement package. Only the 13 target proofs are intentional holes. -/\n\n" + prelude + defs + "\n\n"
    solution = "import HeterogeneousBootstrap.Main\n\n/-! Literal target copies using the complete library proof sources. Uncompiled draft. -/\n\n" + prelude + defs + "\n\n"
    for module, name, args, label in TARGETS:
        sig = signature(module, name)
        challenge += f"/-- {label}. -/\n{sig} := by\n  sorry\n\n"
        solution += f"/-- {label}. -/\n{sig} := by\n  exact HeterogeneousBootstrap.{name}{(' ' + args) if args else ''}\n\n"
    challenge += "end HeterogeneousBootstrapChallenge\n"
    solution += "end HeterogeneousBootstrapChallenge\n"
    palomar = LEAN / "palomar/HeterogeneousBootstrap"
    comparator = {
        "challenge_module": "HeterogeneousBootstrap.Challenge",
        "solution_module": "HeterogeneousBootstrap.Solution",
        "theorem_names": ["HeterogeneousBootstrapChallenge." + t[1] for t in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        palomar / "Challenge.lean": challenge,
        palomar / "Solution.lean": solution,
        palomar / "comparator.json": json.dumps(comparator, indent=2) + "\n",
    }


def source_scan() -> int:
    count = 0
    for path in (LEAN / "HeterogeneousBootstrap").glob("*.lean"):
        text = path.read_text()
        # These sources have no nested block comments.
        text = re.sub(r"/\*[\s\S]*?\*/|/-[\s\S]*?-/|--[^\n]*", "", text)
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", text):
            raise ValueError(f"Forbidden source admission/axiom/evaluation shortcut: {path}")
        count += 1
    return count


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, expected in outputs().items():
        if args.check:
            if not path.exists() or path.read_text() != expected:
                raise SystemExit(f"Target drift: {path}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    n = source_scan()
    print(json.dumps({"literal_targets": len(TARGETS), "canonical_definitions": 12,
                      "library_modules_scanned": n, "lean_executed": False}, indent=2))


if __name__ == "__main__":
    main()
