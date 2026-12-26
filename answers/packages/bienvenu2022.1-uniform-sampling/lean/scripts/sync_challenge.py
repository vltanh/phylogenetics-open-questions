#!/usr/bin/env python3
"""Copy independent definitions and exact target signatures; no Lean invocation."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    "rank_unrank": "s z",
    "unrank_rank": "s x",
    "wordSpec_size": "d q k m",
    "prefixCount_eq_sum": "a m",
    "construction_cardinality": "d n k",
    "constant_fibre_uniform": "D f hf h x",
    "unrank_uniform": "s D f hf h x",
    "mixture_weight_identity": "n k c T hk h",
    "rational_activity_identity": "a b k K hb hk",
    "mixture_point_probability": "T a w s hs h i hT",
}
definitions = (ROOT / "UniformSampling/Defs.lean").read_text()
definitions = definitions[definitions.index("namespace UniformSampling"):].strip()
main = (ROOT / "UniformSampling/Main.lean").read_text()
signatures = {}
for name in TARGETS:
    match = re.search(rf"^theorem {name}\b[\s\S]*? :=", main, re.MULTILINE)
    if not match:
        raise RuntimeError(f"missing target {name}")
    signatures[name] = match.group(0)[:-3].rstrip()
out = ROOT / "palomar/UniformSampling"
out.mkdir(parents=True, exist_ok=True)
challenge = """import Mathlib

/-! Independent Palomar challenge. These are construction-record, finite-fibre
and arithmetic targets. The graph/word correspondence and literal adjacency-list
refinement are explicitly outside the formal scope. The sorry placeholders below
are intentional challenge holes; Solution and the library contain none. -/

-- BEGIN SHARED DEFINITIONS
""" + definitions + "\n-- END SHARED DEFINITIONS\n\n"
challenge += "namespace UniformSamplingChallenge\n\nopen UniformSampling\n\n"
solution = """import UniformSampling.Main

/-! The independent Challenge's exact statements, with proof terms from the
library. Reviewed draft only: no compilation or kernel check has been run. -/

namespace UniformSamplingChallenge

open UniformSampling

"""
for name, args in TARGETS.items():
    challenge += signatures[name] + " := by\n  sorry\n\n"
    solution += signatures[name] + " := by\n  exact UniformSampling." + name + " " + args + "\n\n"
challenge += "end UniformSamplingChallenge\n"
solution += "end UniformSamplingChallenge\n"
(out / "Challenge.lean").write_text(challenge)
(out / "Solution.lean").write_text(solution)
(out / "comparator.json").write_text(json.dumps({
    "challenge_module": "UniformSampling.Challenge",
    "solution_module": "UniformSampling.Solution",
    "theorem_names": ["UniformSamplingChallenge." + name for name in TARGETS],
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}, indent=2) + "\n")
print(f"Synchronized independent definitions and {len(TARGETS)} target signatures.")
