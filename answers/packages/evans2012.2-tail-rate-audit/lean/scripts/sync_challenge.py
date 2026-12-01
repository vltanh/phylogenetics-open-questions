#!/usr/bin/env python3
"""Regenerate exact Palomar target signatures; no Lean compilation is performed."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("integral_relative_error", "Transfer", "Lemma 1", "nu f g eps hf hg hpoint hG"),
    ("relative_error_compose", "Transfer", "Lemma 2", "F G A eps delta hG hA heps hdelta hFG hGA"),
    ("tail_rate", "Transfer", "Theorem 3", "f g A C lam x hC hlam hx h"),
    ("eventual_tail_rate", "Transfer", "Corollary 4", "f g A C lam x0 hC hlam h"),
    ("hwang_normalization", "Gap", "Lemma 5(a)", "mu x hmu hx"),
    ("spectral_factor_scale", "Gap", "Lemma 5(b)", "lam c w hlam hc hw"),
    ("star_depths_pos", "Gap", "Theorem 6(a)", "lam eps hlam heps heps1"),
    ("centered_star_eq", "Gap", "Theorem 6(b)", "lam eps"),
    ("star_characteristic", "Gap", "Theorem 6(c)", "lam eps t"),
    ("physical_star_normalization", "Gap", "Theorem 6(d)", "lam eps"),
    ("rank_two_ratio_small", "Gap", "Theorem 7", "nu lam x delta hlam hx hdelta"),
    ("no_uniform_half_error", "Gap", "Corollary 8", "nu lam x hlam hx"),
]

def signature(text, name):
    return re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by\n", text,
                     re.MULTILINE).group(0).split(" := by\n")[0]

defs = (ROOT / "TailRate/Defs.lean").read_text()
shared = defs.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]
prefix = "import Mathlib\n\nopen MeasureTheory Filter Set\nopen scoped BigOperators\n\n"
challenge = prefix + "-- BEGIN SHARED DEFINITIONS\n" + shared + "-- END SHARED DEFINITIONS\n\n"
challenge += "namespace TailRateChallenge\nopen TailRate\n\n"
solution = "import TailRate.Main\n\nopen MeasureTheory Filter Set\nopen scoped BigOperators\n\n"
solution += "namespace TailRateChallenge\nopen TailRate\n\n"
mapping = []
for name, module, paper, arguments in TARGETS:
    sig = signature((ROOT / f"TailRate/{module}.lean").read_text(), name)
    challenge += f"/-- {paper}. Deliberate challenge placeholder. -/\n{sig} := by\n  sorry\n\n"
    solution += f"/-- {paper}. -/\n{sig} := by\n  exact TailRate.{name} {arguments}\n\n"
    mapping.append({"paper": paper, "declaration": f"TailRate.{name}",
                    "module": f"TailRate.{module}", "target": f"TailRateChallenge.{name}"})
challenge += "end TailRateChallenge\n"
solution += "end TailRateChallenge\n"
(ROOT / "palomar/TailRate/Challenge.lean").write_text(challenge)
(ROOT / "palomar/TailRate/Solution.lean").write_text(solution)
(ROOT.parent / "checks/theorems.json").write_text(json.dumps(mapping, indent=2) + "\n")
(ROOT / "palomar/TailRate/comparator.json").write_text(json.dumps({
    "challenge_module": "TailRate.Challenge", "solution_module": "TailRate.Solution",
    "theorem_names": [r["target"] for r in mapping],
    "definition_names": ["TailRate."+n for n in ["tailIntegral", "amplitude", "spectralFactor",
        "rankTwoLeading", "rankTwoTail", "centering", "starDepths", "centeredStar", "starMatrix", "TailInputs"]],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "enable_nanoda": True
}, indent=2) + "\n")
audit = "import TailRate.Main\n\n" + "\n".join("#print axioms "+r["declaration"] for r in mapping) + "\n"
(ROOT / "scripts/Audit.lean").write_text(audit)
print(f"Generated {len(TARGETS)} exactly copied target signatures and shared definitions.")
