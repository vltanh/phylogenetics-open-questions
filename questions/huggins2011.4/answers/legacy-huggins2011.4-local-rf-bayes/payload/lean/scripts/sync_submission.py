#!/usr/bin/env python3
"""Create/check the independent Challenge, matching Solution, and target list.

This checks source text. It does NOT elaborate Lean, compare kernel expressions,
check axioms transitively, or replace the configured Comparator.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Main", "dist_eq_card", "T U"),
    ("Main", "majority_feasible", "p trees compat hp ht A"),
    ("Main", "medianCost_le", "p trees A T"),
    ("Main", "linearRisk_eq_iff", "p trees A T"),
    ("Main", "rule_iff_between", "p trees A T"),
    ("Main", "active_clique", "trees C T"),
    ("Main", "optimal_active_certificate", "p trees compat hp ht C T hopt"),
    ("Main", "optimal_iff_clique_consensus", "p trees compat hp ht C T _hT"),
    ("Main", "optimal_observed_ball", "p trees compat hp ht C hC j hpj T _hT hopt"),
    ("Main", "retained_mass_monotone", "p trees C D hCD A B hC hD"),
    ("Main", "uniform_mass", "A"),
    ("Main", "phylogenetic_majority", "anchor p trees hp ht A"),
    ("Quartet", "quartet_star_risk", "C"),
    ("Quartet", "quartet_binary_risk", "C i hC"),
    ("Quartet", "quartet_boundary", "C hC"),
]


def header(module, name):
    text = (ROOT / "LocalRF" / (module + ".lean")).read_text()
    match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b", text)
    if not match:
        raise ValueError(name)
    end = text.index(":=", match.start())
    return text[match.start():end].rstrip()


def expected():
    source = (ROOT / "LocalRF/Defs.lean").read_text()
    imports = "".join(line + "\n" for line in source.splitlines() if line.startswith("import "))
    definitions = source.split("namespace LocalRF", 1)[1]
    prelude = ("\nnamespace LocalRFChallenge\n\nopen Finset LocalRF\nopen scoped symmDiff\n\n"
               "variable {I F : Type*} [Fintype I] [DecidableEq I] "
               "[Fintype F] [DecidableEq F]\n\n")
    challenge = (imports + "\n/- Independent specification; intentional proof holes only here. -/\n"
                 "namespace LocalRF" + definitions + prelude)
    solution = "import LocalRF.Quartet\n" + prelude
    for module, name, args in TARGETS:
        sig = header(module, name)
        challenge += sig + " := by\n  sorry\n\n"
        solution += sig + " := by\n  exact LocalRF." + name + " " + args + "\n\n"
    challenge += "end LocalRFChallenge\n"
    solution += "end LocalRFChallenge\n"
    config = {
        "challenge_module": "LocalRF.Challenge", "solution_module": "LocalRF.Solution",
        "theorem_names": ["LocalRFChallenge." + name for _, name, _ in TARGETS],
        "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import LocalRF.Solution\n\n" + "\n".join(
        "#print axioms LocalRFChallenge." + name for _, name, _ in TARGETS) + "\n"
    return {"palomar/LocalRF/Challenge.lean": challenge,
            "palomar/LocalRF/Solution.lean": solution,
            "palomar/LocalRF/comparator.json": json.dumps(config, indent=2) + "\n",
            "scripts/Audit.lean": audit}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in expected().items():
        target = ROOT / path
        if args.check:
            if target.read_text() != content:
                raise SystemExit("Submission source differs: " + path)
        else:
            target.write_text(content)
    for path in [*(ROOT / "LocalRF").glob("*.lean"), ROOT / "palomar/LocalRF/Solution.lean"]:
        text = path.read_text()
        # No proof admissions, problem axioms, or native reduction shortcuts.
        for token in ("sorry", "admit", "axiom", "native_decide"):
            if re.search(r"\b" + token + r"\b", text):
                raise SystemExit(f"Forbidden proof token {token}: {path}")
    print(json.dumps({"source_interfaces": "matched", "targets": len(TARGETS),
                      "proof_admissions": 0}))


if __name__ == "__main__":
    main()
