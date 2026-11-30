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
}
def generated():
 defs = (ROOT / "lean/SparseSPIn/Defs.lean").read_text()
 body = defs.split("namespace SparseSPIn\n", 1)[1].rsplit("end SparseSPIn", 1)[0]
 main = (ROOT / "lean/SparseSPIn/Main.lean").read_text()
 prefix = "\nnoncomputable section\nopen scoped BigOperators\n\nnamespace SparseSPInChallenge\n"
 challenge = "import Mathlib\n" + prefix + body
 solution = "import SparseSPIn.Main\n" + prefix + body
 for name, (args, _) in TARGETS.items():
  match = re.search(r"^theorem " + name + r"\b.*? := by", main, re.M | re.S)
  assert match, name
  header = match.group()[:-len(" := by")]
  challenge += "\n" + header + " := by\n  sorry\n"
  solution += "\n" + header + f" := by\n  exact SparseSPIn.{name} {args}\n"
 challenge += "\nend SparseSPInChallenge\n"
 solution += "\nend SparseSPInChallenge\n"
 comparator = {"challenge_module":"SparseSPIn.Challenge", "solution_module":"SparseSPIn.Solution",
  "theorem_names":["SparseSPInChallenge." + n for n in TARGETS], "definition_names":[],
  "permitted_axioms":["propext","Quot.sound","Classical.choice"],"enable_nanoda":True}
 audit = "import SparseSPIn.Main\n\n" + "\n".join("#print axioms SparseSPIn." + n for n in TARGETS) + "\n"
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
