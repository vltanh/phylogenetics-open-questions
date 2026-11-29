#!/usr/bin/env python3
"""Generate/compare standalone Challenge definitions and exact Solution statements."""
from pathlib import Path
import re, sys, json
root = Path(__file__).resolve().parents[1]
targets = [
 ("Main", "split_fiber_card", "U A hAU m k hk"),
 ("Mean", "sampleMean_diversity", "U m edges A hA length f"),
 ("Mean", "expected_bwpd", "U m edges A hA length θ"),
 ("Mean", "exponent_robustness_counterexample", ""),
 ("Bias", "sampleMean_average", "U m hm hmN v"),
 ("Bias", "sampleMean_concave_le", "U m hm hmN v hv g hg"),
 ("Bias", "concave_balance_profile", "θ hθ0 hθ1"),
 ("Bias", "expected_balance_profile_le", "U m hm hmN v hv θ hθ0 hθ1"),
 ("Depth", "sampleMean_nested", "U m l hml hlN F"),
 ("Depth", "concave_depth_monotone", "U m l hm hml hlN v hv g hg"),
 ("BalanceOne", "balance_one_unbiased_iff", "U A hAU hsmall m hm hmN"),
 ("BalanceOne", "expected_bwpd_one_unbiased_iff", "U edges A length hAU hsmall hl m hm hmN"),
 ("CovarianceCounting", "three_fiber_card", "A B C hAB hAC hBC m i j hij"),
 ("CovarianceCounting", "sampleMean_three", "A B C hAB hAC hBC m h"),
 ("Covariance", "joint_disjoint", "A B C hAB hAC hBC m f g"),
 ("Covariance", "joint_nested", "A B C hAB hAC hBC m f g"),
 ("Covariance", "sampleMean_joint_laminar", "U A B hA hB hcomp m f g"),
 ("Covariance", "variance_sum", "U m E length F"),
 ("Covariance", "variance_diversity", "U m E length side score hside hlam"),
 ("Tail", "balanceWeight_eq_balancePower", "θ m k hk"),
 ("Tail", "balance_tail_transform", "m w h hzero"),
 ("CovarianceCounting", "triangle_card_le", "m"),
]
defs = (root / "Rarefaction/Defs.lean").read_text()
extra_defs = (root / "Rarefaction/CovarianceDefs.lean").read_text()
extra_defs = extra_defs[extra_defs.index("namespace Rarefaction"):]
defs = "import Mathlib\n" + defs + "\n" + extra_defs
challenge = defs + "\nnamespace RarefactionChallenge\nopen Finset Rarefaction\n\n"
solution = "import Rarefaction.Depth\nimport Rarefaction.BalanceOne\nimport Rarefaction.Covariance\nimport Rarefaction.Tail\n\nnamespace RarefactionChallenge\nopen Finset Rarefaction\n\n"
for mod, name, args in targets:
    src = (root / f"Rarefaction/{mod}.lean").read_text()
    match = re.search(r"^theorem " + re.escape(name) + r"\b.*? := by", src, re.M | re.S)
    if match is None:
        raise RuntimeError(f"Cannot find theorem statement {name}")
    statement = match[0][:-len(" := by")]
    challenge += statement + " := by\n  sorry\n\n"
    solution += statement + f" := by\n  exact Rarefaction.{name}" + (" " + args if args else "") + "\n\n"
challenge += "end RarefactionChallenge\n"
solution += "end RarefactionChallenge\n"
outputs = {
 "palomar/Rarefaction/Challenge.lean": challenge,
 "palomar/Rarefaction/Solution.lean": solution,
 "palomar/Rarefaction/comparator.json": json.dumps({
   "challenge_module": "Rarefaction.Challenge",
   "solution_module": "Rarefaction.Solution",
   "theorem_names": ["RarefactionChallenge."+n for _,n,_ in targets],
   "definition_names": [],
   "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
   "enable_nanoda": True,
 }, indent=2)+"\n",
}
check = "--check" in sys.argv
for filename, content in outputs.items():
    out = root / filename
    if check:
        if not out.exists() or out.read_text() != content:
            raise SystemExit(f"Generated file differs: {filename}")
    else:
        out.write_text(content)
print("Challenge definitions and statements synchronized." if not check else "Challenge/Solution synchronization checked.")
