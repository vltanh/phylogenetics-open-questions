#!/usr/bin/env python3
"""Synchronize standalone definitions and exact theorem signatures; no Lean run."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "TemperingBarriers"
SUB = ROOT / "palomar" / "TemperingBarriers"
TARGETS = [
    ("Topology", "fifteen_distinct_encodings", "", "Lemma 4.1"),
    ("Topology", "peaks_not_adjacent", "", "Lemma 4.1"),
    ("Topology", "topology_exit", "top G hab hno hx hm hy", "Lemma 4.1"),
    ("Products", "permutation_preserves_allIn", "hx σ hy", "Lemma 2.1"),
    ("Products", "replica_exit", "hR hxy hx hy", "Lemma 2.1"),
    ("Products", "allIn_mass", "ν A", "Lemma 2.2"),
    ("Products", "exitLayer_mass_bound", "ν hr", "Lemma 2.2"),
    ("Products", "choose_cold_peak", "ν hB hdisj", "Lemma 2.2"),
    ("Trajectories", "trajectory_escape", "μ A E q hstep hE n", "Lemma 2.3"),
    ("Trajectories", "conditional_survival", "μ A E q hA hp hstep hE n", "Lemma 2.3"),
    ("Trajectories", "coupled_cold_bias", "μ ν Y A C R r hA hC hY hlaw hmove hR hr hp cold hcold n", "Theorem 2.4"),
    ("Tempering", "integrated_tempering_gap", "m ell q hbeta hD hC hsub hq hL hU hqD hqC hfA hfC hp", "Lemma 3.1"),
    ("Tempering", "normalization_preserves_gap", "hZ h", "Lemma 3.1"),
    ("Tempering", "prior_power_envelope", "hx hb0 hb1", "Lemma 3.2"),
    ("Tempering", "prior_power_integrals", "m rho hrho hb0 hb1 hC hD hpatch hrC hpC hpD", "Lemma 3.2"),
    ("Tempering", "sum_temperature_bound", "hb hgap hK", "Theorem 3.3"),
    ("Tempering", "coupled_cold_bias_exponential", "μ ν Y A C R beta hb hgap hK hA hC hY hlaw hmove hR hr hp cold hcold n", "Theorem 3.3"),
    ("Tempering", "temperature_resource_bound", "hlow hclose", "Corollary 3.4"),
]


def outputs():
    definitions = (LIB / "Defs.lean").read_text()
    common = """\nnamespace TemperingBarriersChallenge
open TemperingBarriers MeasureTheory Set
open scoped BigOperators
variable {I X W : Type*} [Fintype I] [DecidableEq I]
  [MeasurableSpace X] [MeasurableSpace W]
\n"""
    challenge = definitions + common
    solution = """module
public import TemperingBarriers.Main
@[expose] public section
noncomputable section
""" + common
    for module, name, args, paper in TARGETS:
        src = (LIB / f"{module}.lean").read_text()
        start = src.index(f"theorem {name}")
        end = src.index(":= by", start)
        signature = src[start:end]
        challenge += f"/-- {paper}; intentional specification hole. -/\n" + signature + ":= by\n  sorry\n\n"
        solution += f"/-- {paper}; same statement as the Challenge. -/\n" + signature + ":= by\n  exact TemperingBarriers." + name + (" " + args if args else "") + "\n\n"
    challenge += "end TemperingBarriersChallenge\n"
    solution += "end TemperingBarriersChallenge\n"
    audit = "import TemperingBarriers.Main\n\n" + "\n".join(
        f"#print axioms TemperingBarriers.{name}" for _, name, _, _ in TARGETS) + "\n"
    cfg = {
        "challenge_module": "TemperingBarriers.Challenge",
        "solution_module": "TemperingBarriers.Solution",
        "theorem_names": ["TemperingBarriersChallenge." + name for _, name, _, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        SUB / "Challenge.lean": challenge,
        SUB / "Solution.lean": solution,
        SUB / "comparator.json": json.dumps(cfg, indent=2) + "\n",
        ROOT / "scripts" / "Audit.lean": audit,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    for path, expected in outputs().items():
        if args.check:
            assert path.read_text() == expected, f"out of sync: {path}"
        else:
            path.write_text(expected)
    sources = list(LIB.glob("*.lean")) + [SUB / "Solution.lean"]
    for path in sources:
        src = path.read_text()
        # The forbidden tokens are absent from proof source; Challenge alone
        # intentionally contains specification holes.
        for token in ("sorry", "admit", "axiom", "native_decide"):
            assert not re.search(r"\b" + token + r"\b", src), f"{token}: {path}"
    print(f"PASS: {len(TARGETS)} exact statement copies; identical definitions; no proof holes")
    print("Lean elaboration, kernel audit, and Comparator were not run.")


if __name__ == "__main__":
    main()
