#!/usr/bin/env python3
"""Generate/check independent Palomar interfaces against fixed source definitions.

Challenge imports only Mathlib and copies the definitions. Solution imports the
complete proof library and exports the exact same statement signatures. This is
a source correspondence check, not elaboration or a kernel check.
"""
from pathlib import Path
import argparse
import json
import re

LEAN=Path(__file__).resolve().parents[1]
TARGETS=[
    "metric_triangle", "metric_positive", "metric_symmetric", "metric_zero_iff",
    "score_eq_counts", "pair_equal_length", "within_displacement_lower",
    "intersection_anchor_bound", "matching_displacement_upper", "displacement_upper",
    "homScore_decomposition", "hom_budget_lower", "hom_global_lower",
    "block_has_length", "block_changes", "block_score_inflation", "hom_transfer_score",
    "hom_score_base", "hom_score_joined", "frozen_profile_anchors",
    "block_frozen_profile", "full_budget_lower_le", "full_exact_budget",
    "full_global_endpoint", "full_local_iff", "hom_integer_family",
    "full_integer_barrier", "ratio_identity"
]


def block(path,start,end):
    return path.read_text().split(start,1)[1].split(end,1)[0].strip()+"\n"


def declarations():
    result={}
    for path in sorted((LEAN/"RowBarrier").glob("*.lean")):
        text=path.read_text()
        for match in re.finditer(r"^(?:theorem|lemma)\s+(\w+)\b([\s\S]*?)\s*:=\s*by",text,re.M):
            name=match.group(1)
            if name in TARGETS:
                result[name]=(f"theorem {name}{match.group(2)}",str(path.relative_to(LEAN)))
    assert set(result)==set(TARGETS),set(TARGETS)-set(result)
    return result


def args(header):
    # Read only top-level explicit binder groups, stopping at the result colon.
    rest=header.split(" ",2)[2]
    result=[]; at=0
    while at<len(rest):
        if rest[at].isspace(): at+=1; continue
        if rest[at]==":": break
        if rest[at]!="(": raise AssertionError((rest[at:],header))
        depth=1; end=at+1
        while depth:
            depth+=(rest[end]=="(")-(rest[end]==")")
            end+=1
        inside=rest[at+1:end-1]
        names=inside.split(":",1)[0].strip().split()
        result.extend(names)
        at=end
    return result


def outputs():
    defs=block(LEAN/"RowBarrier/Defs.lean","-- BEGIN SHARED DEFINITIONS","-- END SHARED DEFINITIONS")
    defs+="\n"+block(LEAN/"RowBarrier/LongDefs.lean","-- BEGIN SHARED LONG DEFINITIONS","-- END SHARED LONG DEFINITIONS")
    interface=("\nnamespace RowBarrierChallenge\n\nopen RowBarrier\n\n"
      "variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]\n\n")
    challenge="module\n\npublic import Mathlib.Tactic\npublic import Mathlib.Data.Finset.Prod\n\n@[expose] public section\n\n"+defs+interface
    solution="module\n\npublic import RowBarrier.Main\n\n@[expose] public section\n"+interface
    decs=declarations()
    for name in TARGETS:
        header,_=decs[name]
        implicit="".join(f" ({t} := {t})" for t in ["α","β"] if t in header)
        applied=" ".join(args(header))
        challenge+=header+" := by\n  sorry\n\n"
        solution+=header+f" := by\n  exact RowBarrier.{name}{implicit} {applied}\n\n"
    challenge+="end RowBarrierChallenge\n"
    solution+="end RowBarrierChallenge\n"
    defnames=re.findall(r"^(?:def|inductive)\s+(\w+)",defs,re.M)
    config={"challenge_module":"RowBarrier.Challenge","solution_module":"RowBarrier.Solution",
            "theorem_names":["RowBarrierChallenge."+x for x in TARGETS],
            "definition_names":[],
            "permitted_axioms":["propext","Quot.sound","Classical.choice"],"enable_nanoda":True}
    audits="module\n\npublic import RowBarrier.Main\n\n"+"\n".join("#print axioms RowBarrier."+x for x in TARGETS)+"\n"
    mapping={x:{"module":decs[x][1],"challenge":"RowBarrierChallenge."+x} for x in TARGETS}
    return {
      LEAN/"palomar/RowBarrier/Challenge.lean":challenge,
      LEAN/"palomar/RowBarrier/Solution.lean":solution,
      LEAN/"palomar/RowBarrier/comparator.json":json.dumps(config,indent=2)+"\n",
      LEAN/"scripts/Audit.lean":audits,
      LEAN.parent/"docs/target-map.json":json.dumps(mapping,indent=2)+"\n",
      LEAN.parent/"docs/fixed-definitions.json":json.dumps(["RowBarrier."+x for x in defnames],indent=2)+"\n"
    }


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--check",action="store_true");a=ap.parse_args()
    for path,text in outputs().items():
        if a.check: assert path.read_text()==text,str(path)
        else: path.write_text(text)
    print(f"{'Checked' if a.check else 'Generated'} {len(TARGETS)} independent matching targets.")
