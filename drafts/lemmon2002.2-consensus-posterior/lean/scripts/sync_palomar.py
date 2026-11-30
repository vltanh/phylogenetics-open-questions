#!/usr/bin/env python3
"""Generate or check independent definitions and exact theorem signatures."""
from pathlib import Path
import argparse, json, re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Likelihood", "good_formula", "x", "Proposition 2.1"),
    ("Likelihood", "bad_formula", "x", "Proposition 2.1"),
    ("Likelihood", "likelihood_gap", "x", "Proposition 2.1"),
    ("Likelihood", "likelihood_order", "hx hx1", "Proposition 2.1"),
    ("Likelihood", "exact_likelihoods", "", "Proposition 2.1"),
    ("Likelihood", "mean_transition_on", "hlu a b", "Proposition 2.2"),
    ("Integral", "raw_box_evidence_eq", "l u s", "Proposition 2.2"),
    ("Integral", "raw_box_eq_pruning", "hlu s", "Proposition 2.2"),
    ("Integral", "raw_evidence_eq", "s", "Proposition 2.2"),
    ("Integral", "raw_integrated_posterior", "", "Proposition 2.2"),
    ("Likelihood", "posterior_between", "hx hx1", "Proposition 2.2"),
    ("Likelihood", "posterior_saturation_limit", "", "Proposition 2.2"),
    ("Probability", "kernel_sum", "rate x", "Theorem 3.1"),
    ("Probability", "kernel_hit_bad", "rate x a ha", "Theorem 3.1"),
    ("Probability", "kernel_drift", "rate hr δ hδ x", "Theorem 3.1"),
    ("Probability", "mixed_mass_bound", "rate hr δ hδ1 hδ μ hμ t", "Theorem 3.1"),
    ("Probability", "absorption_limit", "hn rate hr δ hδ0 hδ1 hδ μ hμ0 hμ1", "Theorem 3.1"),
    ("Main", "strict_terminal", "hn q hq0 hq1 a", "Corollary 3.2"),
    ("Main", "probability_terminal", "hn q hq0 hq1 a", "Corollary 3.2"),
    ("Main", "strict_tail", "q hq0 hq1 t", "Corollary 3.2"),
    ("Main", "pair_initial_formula", "", "Proposition 3.3"),
    ("Main", "population_limit", "q h1 h1' h2 h2'", "Corollary 3.2"),
    ("Main", "total_variation_limit", "q h1 h1' h2 h2'", "Theorem 4.1"),
    ("Main", "finite_error", "n hn", "Theorem 4.1"),
    ("Main", "error_increases", "n hn", "Theorem 4.1"),
    ("Main", "symmetric_tv_limit", "q h1 h1' h2 h2' p hp0 hp1", "Theorem 4.2"),
    ("Main", "saturation_error_limit", "", "Theorem 4.2"),
]


def generate():
    defs = (ROOT/"ConsensusPosterior/Defs.lean").read_text()
    challenge = defs + "\n/-! Independent target statements: intentional holes follow. -/\n"
    solution = "import ConsensusPosterior.Main\n\nnoncomputable section\nopen scoped BigOperators\nopen Filter\n"
    suffix = "\nnamespace ConsensusPosteriorChallenge\nopen ConsensusPosterior\n\n"
    challenge += suffix
    solution += suffix
    for module, name, args, paper in TARGETS:
        text = (ROOT/f"ConsensusPosterior/{module}.lean").read_text()
        match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b[\s\S]*? := by", text)
        if not match:
            raise ValueError(f"signature missing: {name}")
        header = match.group(0)
        challenge += f"/-- {paper}. -/\n{header}\n  sorry\n\n"
        solution += f"/-- {paper}; source-reviewed proof draft. -/\n{header}\n  exact ConsensusPosterior.{name} {args}\n\n"
    challenge += "end ConsensusPosteriorChallenge\n"
    solution += "end ConsensusPosteriorChallenge\n"
    config = {"challenge_module":"ConsensusPosterior.Challenge",
              "solution_module":"ConsensusPosterior.Solution",
              "theorem_names":[f"ConsensusPosteriorChallenge.{x[1]}" for x in TARGETS],
              "definition_names":[], "permitted_axioms":["propext","Quot.sound","Classical.choice"],
              "enable_nanoda":True}
    return {"Challenge.lean":challenge, "Solution.lean":solution,
            "comparator.json":json.dumps(config,indent=2)+"\n"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    generated = generate()
    dst = ROOT/"palomar/ConsensusPosterior"
    for name, text in generated.items():
        path = dst/name
        if args.check:
            assert path.read_text() == text, f"out of sync: {path}"
        else:
            path.write_text(text)
    for path in list((ROOT/"ConsensusPosterior").glob("*.lean")) + [dst/"Solution.lean"]:
        assert not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", path.read_text()), path
    assert len(re.findall(r"\bsorry\b",(dst/"Challenge.lean").read_text())) == len(TARGETS)
    print(json.dumps({"targets":len(TARGETS),"definition_copy":"identical",
                      "headers":"identical","proof_admissions":0,"compiled":False}))


if __name__ == "__main__":
    main()
