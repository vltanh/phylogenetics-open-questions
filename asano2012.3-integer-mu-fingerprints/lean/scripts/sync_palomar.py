#!/usr/bin/env python3
"""Generate/check the independent challenge and exact theorem signatures.

This is a textual synchronization check. It does not elaborate or kernel-check
Lean. The Challenge imports only Mathlib and has deliberate proof placeholders;
the Solution imports the substantive proof library, as in the reference layout.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Paths", "pathCount_new", "N mark children a", "Lemma 2.1"),
    ("Paths", "count_eq_eval", "N i a", "Lemma 2.1"),
    ("Paths", "eval_eq_linearHash", "N w i", "Lemma 2.2"),
    ("Paths", "mass_eq_total_paths", "N i", "Lemma 2.2"),
    ("Paths", "mass_bound", "N i", "Lemma 2.3"),
    ("Paths", "scalar_bound_by_mass", "N w i", "Lemma 2.3"),
    ("Paths", "scalar_bound", "N w i", "Lemma 2.3"),
    ("Paths", "additionTrace_length", "N", "Lemma 2.4"),
    ("Collision", "scalar_collision_count", "v u hne", "Lemma 3.1"),
    ("Collision", "pair_collision_count", "Q t v u", "Lemma 3.2"),
    ("Collision", "bad_sample_count", "Q t v", "Theorem 3.3"),
    ("Distance", "distance_eq_symmetric_difference", "s t", "Lemma 4.1"),
    ("Distance", "distance_map_le", "s t f", "Lemma 4.1"),
    ("Distance", "distance_map_eq_of_injOn", "s t f hf", "Lemma 4.2"),
    ("Distance", "distance_refinement", "s t h p", "Lemma 4.3"),
    ("Distance", "estimate_le_true", "N N' W", "Corollary 4.4"),
    ("Distance", "estimate_refines", "N N' W ρ", "Corollary 4.4"),
    ("Main", "computedSketches_eq", "N W", "Theorem 5.1(a)"),
    ("Main", "computed_le_true", "N N' W", "Theorem 5.1(b)"),
    ("Main", "exact_of_not_bad", "N N' W hW", "Theorem 5.1(c)"),
    ("Main", "network_failure_count", "N N' Q t", "Theorem 5.1(d)"),
    ("Main", "network_failure_probability", "N N' Q t hQ", "Theorem 5.1(d)"),
    ("Main", "computed_refines", "N N' W ρ", "Theorem 5.1(e)"),
    ("Modular", "modular_eval_eq", "N w i", "Lemma 6.1"),
    ("Modular", "pathCount_le_power", "N hn i a", "Lemma 6.1"),
    ("Modular", "prime_divisor_count", "hD hbound", "Lemma 6.2"),
    ("Modular", "fixed_prime_collision_count", "P q v u a ha", "Lemma 6.3"),
    ("Modular", "prime_scalar_collision_count", "P hsize v u hne hv hu", "Lemma 6.4"),
    ("Modular", "modular_computed_eq", "P N W", "Theorem 6.5(a)"),
    ("Modular", "modular_computed_le", "P N N' W", "Theorem 6.5(b)"),
    ("Modular", "modular_exact_of_not_bad", "P N N' W hW", "Theorem 6.5(c)"),
    ("Modular", "modular_network_failure_count", "P N N' hsize t", "Theorem 6.5(d)"),
    ("Modular", "modular_network_failure_probability", "P N N' hsize hP t", "Theorem 6.5(d)"),
    ("Modular", "modular_computed_refines", "P N N' W ρ", "Theorem 6.5(e)"),
    ("Modular", "modular_scalar_bound", "P N s i", "Lemma 6.6"),
    ("PrimeSupply", "prime_supply_quadratic", "M", "Corollary 6.7"),
    ("PrimeSupply", "exists_small_prime_pool", "M", "Corollary 6.7"),
    ("PrimeSupply", "prime_supply_quasilinear", "M k hk hM hkPow", "Corollary 6.8"),
    ("PrimeSupply", "prime_supply_bitlength", "M", "Corollary 6.8"),
    ("PrimeSupply", "exists_fast_prime_pool", "M", "Corollary 6.8"),
]


def products():
    defs = (ROOT / "MuFingerprint/Defs.lean").read_text()
    shared = defs[defs.index("namespace MuFingerprint"):]
    preamble = (
        "@[expose] public section\n\nnamespace MuFingerprintChallenge\n\n"
        "open scoped BigOperators\nopen MuFingerprint\n\n"
        "variable {α β γ η : Type*} [DecidableEq α] [Fintype α]\n"
        "  [DecidableEq β] [DecidableEq γ] [DecidableEq η]\n\n"
    )
    challenge = (
        "module\n\npublic import Mathlib\n\n"
        "/-! Independent statement-only challenge; deliberate proof holes below.\n"
        "Definitions are byte-synchronized with the substantive library.\n"
        "This module must not import MuFingerprint.Main or the Solution. -/\n\n"
        "@[expose] public section\n\n-- BEGIN SHARED DEFINITIONS\n"
        + shared + "-- END SHARED DEFINITIONS\n\n" + preamble
    )
    solution = (
        "module\n\npublic import MuFingerprint.Modular\n\n"
        "/-! Exact restatements of the independent Challenge, proved by the\n"
        "substantive path, collision and multiset development. Uncompiled draft. -/\n\n"
        + preamble
    )
    for module, name, args, label in TARGETS:
        source = (ROOT / f"MuFingerprint/{module}.lean").read_text()
        match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b[\s\S]*? := by", source)
        if match is None:
            raise ValueError(f"Missing theorem header: {name}")
        header = match.group(0)
        comment = f"/-- {label}; statement copied from MuFingerprint.{module}. -/\n"
        challenge += comment + header + "\n  sorry\n\n"
        solution += comment + header + f"\n  exact MuFingerprint.{name} {args}\n\n"
    challenge += "end MuFingerprintChallenge\n"
    solution += "end MuFingerprintChallenge\n"
    comparator = {
        "challenge_module": "MuFingerprint.Challenge",
        "solution_module": "MuFingerprint.Solution",
        "theorem_names": [f"MuFingerprintChallenge.{n}" for _, n, _, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    base = ROOT / "palomar/MuFingerprint"
    return {
        base / "Challenge.lean": challenge,
        base / "Solution.lean": solution,
        base / "comparator.json": json.dumps(comparator, indent=2) + "\n",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for path, content in products().items():
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        elif not path.exists() or path.read_text() != content:
            raise SystemExit(f"Out of sync: {path.relative_to(ROOT)}")
    print(f"{'Generated' if args.write else 'Verified'} {len(TARGETS)} identical theorem headers and shared definitions (text only).")


if __name__ == "__main__":
    main()
