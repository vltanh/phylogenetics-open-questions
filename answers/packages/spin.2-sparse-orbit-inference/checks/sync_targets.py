#!/usr/bin/env python3
"""Source correspondence only: no Lean elaboration or kernel claim."""
import argparse
import json
from pathlib import Path
import re
ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
 "null_transition_total": ("s hs q hq h", "Theorem 1: transition law"),
 "null_factor_mean": ("s hs q hq h c", "Theorem 1: one-step mean"),
 "finite_expected_wealth": ("s hs q hq t h c w", "Theorem 1: expectation"),
 "finite_crossing_bound": ("s hs q hq hq0 a ha t h c w hw", "Theorem 1: first crossing"),
 "fiber_evidence_zero": ("s hs", "Theorem 2: initial evidence"),
 "fiber_evidence_update": ("s hs c j", "Theorem 2: factorial update"),
 "closed_form_from_empty": ("s hs xs", "Theorem 2: full closed form"),
 "singleton_orbit_blindness": ("s hs x hdistinct", "Theorem 3: singleton blindness"),
 "finite_rank_bound": ("T k", "Proposition 4: finite ranks"),
 "single_deletion_uniform": ("η x j", "Theorem 5: single deletion"),
 "every_proper_marginal_uniform": ("η J hJ x", "Theorem 5: all proper marginals"),
 "perturbed_positive": ("η hη x", "Theorem 6: positivity"),
 "perturbed_normalized": ("hn η", "Theorem 6: normalization"),
 "complement_contrast": ("hn x", "Theorem 6: antisymmetry"),
 "perturbed_not_symmetric": ("hn η hη x", "Theorem 6: noninvariance"),
 "totalVariation_to_uniform": ("η hη", "Theorem 7: attained distance"),
 "symmetry_distance_lower_bound": ("hn η hη q hq", "Theorem 7: symmetric competitor bound"),
 "exact_empirical_second_moment": ("p hp N hN", "Theorem 8: exact block moment"),
 "empirical_second_moment_bound": ("p hp N hN", "Theorem 8: block moment bound"),
 "pair_error_control": ("p x a b", "Theorem 8: simultaneous pair control"),
 "calibrated_block_failure": ("p hp hp0 N hN ε hε hcal", "Theorem 8: calibrated block failure"),
 "calibrated_majority_failure": ("p hp hp0 N hN ε hε hcal r", "Theorem 9: actual majority law"),
 "majority_bound_geometric": ("r", "Theorem 9: geometric risk bound"),
 "pair_median_accuracy": ("p N r ε x med hm hbad", "Theorem 10: simultaneous pair medians"),
 "selector_no_overfit": ("p J R hfree med ε hclose j htrue", "Theorem 10: first accepted true-class bound"),
 "selector_exact": ("p J R hfree med ε hclose j htrue hgap", "Theorem 10: exact deterministic selection"),
 "calibrated_overfit_error": ("p hp hp0 N hN r J R hfree med hm ε hε hcal j htrue", "Theorem 11: finite overfit probability"),
 "calibrated_selector_error": ("p hp hp0 N hN r J R hfree med hm ε hε hcal j htrue hgap", "Theorem 11: finite selection error"),
 "integer_rejection_equivalence": ("D N hN ε hε hcal", "Theorem 11: exact integer decision"),
 "calibrated_selector_squared_power": ("p hp hp0 N hN r J R hfree med hm ε hε hcal j htrue hgap", "Theorem 11: squared-gap power condition"),
 "universal_finite_consistency": ("p hp hp0 J R hfree j htrue hfirst δ hδ", "Theorem 12: universal finite-alphabet consistency"),
}
def generated():
 # Replay the same complete proofs against the independent literal definitions.
 # Recursive copied definitions are not assumed equal through wrapper elaboration.
 solution = "import Mathlib\n\n"
 for filename in ["Defs.lean", "SelectorDefs.lean", "Main.lean", "Moments.lean",
                  "Amplification.lean", "Selector.lean", "Consistency.lean"]:
  part = (ROOT / "lean/SparseSPIn" / filename).read_text()
  part = re.sub(r"(?m)^import [^\n]*\n", "", part)
  part = part.replace("namespace SparseSPIn\n", "namespace SparseSPInChallenge\n")
  part = part.replace("end SparseSPIn\n", "end SparseSPInChallenge\n")
  part = part.replace("SparseSPIn.", "SparseSPInChallenge.")
  solution += part.strip() + "\nend\n\n" # close each module's noncomputable section

 # Preserve module/section binder scopes in the independent Challenge as well.
 challenge = solution
 for name in TARGETS:
  match = re.search(r"^theorem " + re.escape(name) + r"\b.*? := by", challenge, re.M | re.S)
  assert match, name
  proof = match.end() - len(" := by")
  following = re.search(r"\n(?=\S)", challenge[match.end():])
  end = len(challenge) if following is None else match.end() + following.start() + 1
  challenge = challenge[:proof] + " := by\n  sorry\n\n" + challenge[end:]
 assert challenge.count("  sorry\n") == len(TARGETS)
 challenge = challenge.rstrip() + "\n"
 solution = solution.rstrip() + "\n"
 comparator = {"challenge_module":"SparseSPIn.Challenge", "solution_module":"SparseSPIn.Solution",
  "theorem_names":["SparseSPInChallenge." + n for n in TARGETS], "definition_names":[],
  "permitted_axioms":["propext","Quot.sound","Classical.choice"],"enable_nanoda":True}
 audit = "import SparseSPIn.Consistency\n\n" + "\n".join("#print axioms SparseSPIn." + n for n in TARGETS) + "\n"
 return {"lean/palomar/SparseSPIn/Challenge.lean":challenge,
  "lean/palomar/SparseSPIn/Solution.lean":solution,
  "lean/palomar/SparseSPIn/comparator.json":json.dumps(comparator,indent=2)+"\n",
  "lean/scripts/Audit.lean":audit,
  "docs/theorem-map.json":json.dumps({k:v[1] for k,v in TARGETS.items()},indent=2)+"\n"}
def main():
 parser=argparse.ArgumentParser(); parser.add_argument("--check",action="store_true"); args=parser.parse_args()
 for path,content in generated().items():
  dest=ROOT/path
  if args.check: assert dest.read_text()==content,path+" is stale"
  else: dest.write_text(content)
 for p in (ROOT/"lean").rglob("*.lean"):
  if p.name!="Challenge.lean": assert not re.search(r"\b(sorry|admit|axiom)\b",p.read_text()),p
 print(f"PASS: {len(TARGETS)} target headers, copied definitions, no source admissions")
if __name__=="__main__": main()
