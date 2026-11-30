#!/usr/bin/env python3
"""Regenerate the independent Palomar input and exact-signature wrappers.
This checks source correspondence only and never invokes Lean.
"""
from pathlib import Path
import json
import re
import sys
ROOT = Path(__file__).resolve().parents[1]
FILES = ["Defs", "Posterior", "Concentration", "Kernel", "Stability", "LowRank", "Scores", "Oracle"]
DECL = re.compile(r"^(?:@\[[^\n]*\]\s*)? ?(abbrev|def|structure|inductive|theorem) ([A-Za-z_][A-Za-z_0-9]*)\b",re.M)
STOP = re.compile(r"^(?:end(?:\s|$)|namespace\s|variable\s|open\s|noncomputable\s)",re.M)
DEFINITIONS, THEOREMS = [], {}
for stem in FILES:
    source = (ROOT/"AnchorConsistency"/(stem+".lean")).read_text()
    starts = list(DECL.finditer(source))
    for i,match in enumerate(starts):
        end = starts[i+1].start() if i+1 < len(starts) else len(source)
        stop = STOP.search(source,match.end(),end)
        if stop: end = stop.start()
        text = source[match.start():end].rstrip()
        at = text.find("\n/--")
        if at >= 0: text = text[:at].rstrip()
        kind,name = match.groups()
        if kind == "theorem": THEOREMS[name] = text.split(":=",1)[0].strip()
        else: DEFINITIONS.append((kind,name,text))
SELECTED = {
    "marginal_nonnegative":"p i j",
    "marginal_row":"p i",
    "marginal_column":"p j",
    "consistency_valid":"owner P hP",
    "sampled_valid":"hk owner P hP z",
    "anchor_nonnegative":"owner P hP s a b",
    "anchor_le_one":"owner P hP s a b",
    "consistency_lipschitz":"owner P Q hP hQ hε hclose",
    "iterate_lipschitz":"owner P Q hP hQ hε hclose r",
    "shared_anchor_concentration":"Z hZ hIndependent hUniform g hg hk hε",
    "posterior_anchor_concentration":"owner P hP Z hZ hIndependent hUniform hk hε",
    "sampled_rounds_error":"hk owner P hP z hε hclose r",
    "anchor_gram":"owner P hP z a b",
    "anchor_width":"owner z",
    "anchor_width_bound":"owner z hL",
    "initial_representation":"owner P hP z",
    "compact_consistency":"owner D U H hblock hD",
    "next_core_symmetric":"(S := S) U H hH",
    "corrected_symmetric":"owner A hA",
    "doubled_width":"(K := K)",
    "profile_bilinear":"owner D U H hD A B hdisjoint",
    "alignment_score_error":"P Q hη hclose pairs hcard",
    "alignment_optimizer_regret":"P Q pairs hη hclose hcard chosen hchosen a",
    "unique_optimizer_recovery":"score approx herr best chosen hchosen hgap",
    "true_optimizer_is_safe":"score approx herr chosen best hbest",
    "safe_candidate_regret":"score approx herr chosen best a hchosen hsafe",
    "safe_set_exact":"score approx herr chosen best hchosen hbest hgap a",
    "one_letter_realization":"p hp",
    "edge_valid":"u v t ht",
    "exact_oracle_obstruction":"queries u v huv hmiss",
    "clique_valid":"B",
    "clique_unobserved":"B a b h",
    "clique_consistency":"B u v hu hv huv",
    "indistinguishable_error":"q d hd",
}
context = """noncomputable section
open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory
"""
variables = """variable {S R K : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K]
"""
challenge = """import Mathlib

/-! Independent Palomar challenge: this file imports no local development.
Its named placeholders are deliberate submission problems. Development and
Solution contain complete source-reviewed draft proofs. No compilation or
kernel verification is asserted. -/
"""+context+"\nnamespace AnchorConsistency\n"+variables
challenge += "\n-- BEGIN INDEPENDENT DEFINITIONS\n"+"\n\n".join(d for _,_,d in DEFINITIONS)
challenge += "\n-- END INDEPENDENT DEFINITIONS\nend AnchorConsistency\n\n"
common = "namespace AnchorConsistencyChallenge\nopen AnchorConsistency\n"+variables+"\n"
challenge += common
solution = "import AnchorConsistency.Main\n\n"+context+"\n"+common
for name,args in SELECTED.items():
    signature = THEOREMS[name]
    challenge += signature+" := by\n  sorry\n\n"
    solution += signature+" := by\n  exact AnchorConsistency."+name+(" "+args if args else "")+"\n\n"
challenge += "end AnchorConsistencyChallenge\n"
solution += "end AnchorConsistencyChallenge\n"
comparator = {
    "challenge_module":"AnchorConsistency.Challenge", "solution_module":"AnchorConsistency.Solution",
    "theorem_names":["AnchorConsistencyChallenge."+name for name in SELECTED],
    "definition_names":["AnchorConsistency."+name for kind,name,_ in DEFINITIONS if kind in ("def","abbrev")],
    "permitted_axioms":["propext","Quot.sound","Classical.choice"], "enable_nanoda":True}
outputs = {"Challenge.lean":challenge,"Solution.lean":solution,"comparator.json":json.dumps(comparator,indent=2)+"\n"}
folder = ROOT/"palomar"/"AnchorConsistency"
for name,text in outputs.items():
    target = folder/name
    if "--check" in sys.argv: assert target.read_text() == text, name+" is stale"
    else: target.write_text(text)
print(f"{'Checked' if '--check' in sys.argv else 'Wrote'} {len(SELECTED)} exact signatures and {len(DEFINITIONS)} independent definitions.")
