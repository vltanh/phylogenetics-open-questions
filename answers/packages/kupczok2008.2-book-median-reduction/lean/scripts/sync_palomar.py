#!/usr/bin/env python3
"""Build/check independent Challenge and a complete Mathlib-only Solution replay.

No library proof is reused against a separately declared Sample structure.
--check compares bytes; this script never invokes Lean or Lake.
"""
from pathlib import Path
import argparse
import json
import re

LEAN=Path(__file__).resolve().parents[1]
BOOK_MODULES=["Defs","NormBounds","Bounds","Balance","Main","Cones","Orthants"]
GLOBAL_MODULES=["GlobalDefs","Walks","GlobalModel","GlobalCompact","GlobalMedian","GlobalCompression","GlobalDual"]
MODULES=BOOK_MODULES+GLOBAL_MODULES
BOOK_ALIGN=[
 ("Lemma 6", "NormBounds", ["norm_support","norm_quadratic_upper"]),
 ("Lemma 7", "Bounds", ["loss_lower","loss_upper"]),
 ("Theorem 8", "Main", ["spine_optimality_iff"]),
 ("Theorem 9", "Main", ["page_improvement_iff"]),
 ("Theorem 9", "Balance", ["pageCertificate_iff_scalar","certificate_failure_unique"]),
 ("Theorem 10", "Main", ["all_certified_spine_median","one_page_reduction","global_median_in_failed_page"]),
 ("Theorem 11", "Cones", ["exact_cone_lift","cone_program_equivalence"]),
 ("Theorem 12", "Cones", ["weak_duality","exact_dual_optimum"]),
 ("Corollary 13", "Balance", ["page_gap","strict_certificate_unique"]),
 ("Proposition 14", "Orthants", ["orthant_loss_clipping","orthant_median_transfer"]),
 ("Proposition 15", "Main", ["restricted_one_page_reduction","retraction_transfer"]),
]
GLOBAL_ALIGN=[
 ("Theorem 1", "Walks", ["clip_segment_contraction","clip_admissible","clip_intrinsic","clip_loss"]),
 ("Theorem 1", "GlobalModel", ["bounded_geodesic"]),
 ("Lemma 2", "Walks", ["eNorm_box_bound","soc_squared_iff"]),
 ("Lemma 2", "GlobalCompression", ["segment_mask_iff"]),
 ("Theorem 3", "GlobalModel", ["feasible_center_admissible","program_sound","program_complete","zero_cap_coordinates"]),
 ("Theorem 3", "GlobalCompact", ["program_isCompact"]),
 ("Theorem 3", "GlobalMedian", ["program_minimum_to_median","global_median_exists","zero_weights_origin"]),
 ("Theorem 3", "GlobalCompression", ["eNorm_delete_zero_columns","trim_zero_masks"]),
 ("Theorem 4", "GlobalMedian", ["exact_threshold_iff","exact_strict_threshold_iff","exact_gap_certificate","exact_optimum_certificate"]),
 ("Theorem 5", "GlobalDual", ["axis_dual_lower","axis_dual_optimum"]),
]
ALIGN=GLOBAL_ALIGN+BOOK_ALIGN


def text(m):
 return (LEAN/"BookMedian"/(m+".lean")).read_text()


def replace_namespace(s):
 return s.replace("namespace BookMedian", "namespace BookMedianChallenge").replace("end BookMedian", "end BookMedianChallenge")


def theorem_header(src,name):
 found=re.search(r"\btheorem\s+"+re.escape(name)+r"\b",src)
 if not found:raise ValueError(name)
 end=src.index(":=",found.start())
 return src[found.start():end].rstrip()


def expected():
 defs=text("Defs").split("-- BEGIN SHARED DEFINITIONS\n",1)[1].split("-- END SHARED DEFINITIONS",1)[0]
 ortho=text("Orthants").split("-- BEGIN ORTHANT DEFINITIONS\n",1)[1].split("-- END ORTHANT DEFINITIONS",1)[0]
 global_defs=text("GlobalDefs").split("-- BEGIN GLOBAL DEFINITIONS\n",1)[1].split("-- END GLOBAL DEFINITIONS",1)[0]
 trim_defs=text("GlobalCompression").split("-- BEGIN TRIM DEFINITIONS\n",1)[1].split("-- END TRIM DEFINITIONS",1)[0]
 dual_defs=text("GlobalDual").split("-- BEGIN AXIS DUAL DEFINITIONS\n",1)[1].split("-- END AXIS DUAL DEFINITIONS",1)[0]
 challenge="import Mathlib\n\n/-! Independent statement challenge. Intentional theorem placeholders only. -/\n\n"+replace_namespace(defs)
 challenge+='\n'+replace_namespace(global_defs)
 challenge+='\nnoncomputable section\nopen scoped BigOperators InnerProductSpace\nnamespace BookMedianChallenge\n\n'
 names=[]
 for label,module,declarations in BOOK_ALIGN:
  challenge+='section\n'
  if module == "Orthants":
   challenge+='variable {E V : Type*}\nvariable [NormedAddCommGroup E] [InnerProductSpace ℝ E]\nvariable [NormedAddCommGroup V] [InnerProductSpace ℝ V]\n'
   challenge+='variable {d m I K : Type*} [Fintype d] [Fintype m] [Fintype I] [DecidableEq K]\n'
   challenge+=ortho+'\n'
  else:
   challenge+='variable {E V I K : Type*}\nvariable [NormedAddCommGroup E] [InnerProductSpace ℝ E]\nvariable [NormedAddCommGroup V] [InnerProductSpace ℝ V]\nvariable [Fintype I] [DecidableEq K]\n'
  for name in declarations:
   names.append("BookMedianChallenge."+name)
   challenge+='/- '+label+' -/\n'+theorem_header(text(module),name)+' := by\n  sorry\n\n'
  challenge+='end\n\n'
 challenge+='end BookMedianChallenge\nend\n'
 challenge+='\nnoncomputable section\nopen scoped BigOperators\nnamespace BookMedianChallenge.Global\n'
 challenge+='variable {E I : Type*} [Fintype E] [Fintype I]\n'
 challenge+='variable {bad : E → E → Prop} {data : I → Vec E} {M : Vec E} {L : ℕ}\n'
 challenge+='variable {weight : I → ℝ} {z : Masks E I L} {s : State E I L}\n\n'
 challenge+=trim_defs+'\n'+dual_defs+'\n'
 for label,module,declarations in GLOBAL_ALIGN:
  for name in declarations:
   names.append("BookMedianChallenge.Global."+name)
   challenge+='/- '+label+' -/\n'+theorem_header(text(module),name)+' := by\n  sorry\n\n'
 challenge+='end BookMedianChallenge.Global\nend\n'
 solution='import Mathlib\n\n/-! Complete independent replay of every proof module in the Challenge namespace.\nGenerated by scripts/sync_palomar.py; no import of Challenge or BookMedian. -/\n\n'
 for m in MODULES:
  src=re.sub(r'^import .*\n','',text(m),flags=re.M)
  solution+='/- ===== '+m+' ===== -/\n'+replace_namespace(src).strip()+'\n\n'
 comparator={"challenge_module":"BookMedian.Challenge","solution_module":"BookMedian.Solution",
   "theorem_names":names,"definition_names":[],
   "permitted_axioms":["propext","Quot.sound","Classical.choice"],"enable_nanoda":True}
 audit='import BookMedian.Orthants\nimport BookMedian.GlobalCompression\nimport BookMedian.GlobalDual\n\n-- Reproduce the transitive axiom audit of the original library targets.\n'
 for name in names:
  audit+='#print axioms '+name.replace('BookMedianChallenge.','BookMedian.')+'\n'
 mapping=[{"paper":label,"lean":"BookMedian."+("Global." if module in GLOBAL_MODULES else "")+name,
            "module":"BookMedian."+module,
            "challenge":"BookMedianChallenge."+("Global." if module in GLOBAL_MODULES else "")+name}
            for label,module,ds in ALIGN for name in ds]
 return {LEAN/"palomar/BookMedian/Challenge.lean":challenge,
         LEAN/"palomar/BookMedian/Solution.lean":solution.rstrip()+'\n',
         LEAN/"palomar/BookMedian/comparator.json":json.dumps(comparator,indent=2)+'\n',
         LEAN/"scripts/Audit.lean":audit,
         LEAN.parent/"docs/proof-map.json":json.dumps(mapping,indent=2)+'\n'}


def run(check=False):
 out=expected()
 for p,s in out.items():
  if check:
   assert p.read_text()==s, f"out-of-sync: {p}"
  else:
   p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
 return {"mode":"check" if check else "generate", "files":len(out),
         "theorems":sum(len(x[2]) for x in ALIGN),"status":"passed"}

if __name__=="__main__":
 p=argparse.ArgumentParser();p.add_argument("--check",action="store_true")
 print(json.dumps(run(p.parse_args().check),indent=2))
