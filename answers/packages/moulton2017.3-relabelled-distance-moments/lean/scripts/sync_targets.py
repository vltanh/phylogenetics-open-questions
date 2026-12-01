#!/usr/bin/env python3
"""Generate/check independent Challenge and exact matching Solution statements."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "NetworkMoments"
PAL = ROOT / "palomar/NetworkMoments"
GROUPS = [
 ("Fibres", "variable {α κ : Type*}", [
   ("colour_preserving_card", "f g"), ("average_colour_match", "f g")]),
 ("Threshold", "variable {α : Type*} [Fintype α] [DecidableEq α]", [
   ("card_features", "c"), ("overlap_features", "c d e"),
   ("distance_is_multiset_RF", "c d e")]),
 ("Histograms", "", [("histogram_contraction", "s t f g w")]),
 ("Histograms", "variable {α : Type*} [Fintype α] [DecidableEq α]", [
   ("firstMoment_histogram", "F G"), ("secondMoment_histogram", "F G"),
   ("pair_histogram_support_bound", "F")]),
 ("Main", "variable {α : Type*} [Fintype α] [DecidableEq α]", [
   ("multiset_RF_mean", "c d"), ("multiset_RF_variance", "c d")]),
 ("Graph", "variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]", [
   ("graphCluster_relabel", "E leaf e v"), ("graphMultiplicity_relabel", "E leaf e A")]),
]


def generated():
    definitions = (LIB/"Defs.lean").read_text().split("namespace NetworkMoments",1)[1]
    definitions = "namespace NetworkMoments" + definitions
    challenge = "import Mathlib\n\n-- BEGIN SHARED DEFINITIONS\n" + definitions + "\n-- END SHARED DEFINITIONS\n"
    solution = "import NetworkMoments.Graph\n"
    shared = "\nnamespace NetworkMomentsChallenge\nopen Finset NetworkMoments\nnoncomputable section\n"
    challenge += shared
    solution += shared
    names = []
    for module, variables, targets in GROUPS:
        prefix = "\nsection\n"+variables+"\n\n"
        challenge += prefix
        solution += prefix
        source=(LIB/(module+".lean")).read_text()
        for name, args in targets:
            header=re.search(r"(?m)^theorem "+name+r"\b[\s\S]*? := by",source).group(0)
            challenge += header+"\n  sorry\n\n"
            solution += header+"\n  exact NetworkMoments."+name+" "+args+"\n\n"
            names.append("NetworkMomentsChallenge."+name)
        challenge += "end\n"
        solution += "end\n"
    end="\nend\nend NetworkMomentsChallenge\n"
    return challenge+end, solution+end, names


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    challenge,solution,names=generated()
    files={"Challenge.lean":challenge,"Solution.lean":solution,
      "comparator.json":json.dumps({"challenge_module":"NetworkMoments.Challenge",
        "solution_module":"NetworkMoments.Solution","theorem_names":names,
        "definition_names":[],"permitted_axioms":["propext","Quot.sound","Classical.choice"],
        "enable_nanoda":True},indent=2)+"\n"}
    for name,content in files.items():
        if args.check:
            assert (PAL/name).read_text()==content, "out of sync: "+name
        else:
            (PAL/name).write_text(content)
    for p in [*LIB.glob("*.lean"),PAL/"Solution.lean"]:
        assert not re.search(r"\b(sorry|admit|sorryAx)\b",p.read_text()),p
        assert not re.search(r"(?m)^\s*(axiom|opaque)\s",p.read_text()),p
    audit="import NetworkMoments.Graph\n\n"+"\n".join(
        "#print axioms NetworkMoments."+n.split(".")[-1] for n in names)+"\n"
    p=ROOT/"scripts/Audit.lean"
    if args.check:
        assert p.read_text()==audit
    else:
        p.write_text(audit)
    print(json.dumps({"targets":len(names),"shared_definitions":"literal match",
        "solution_and_library_admissions":0,"status":"source checks only; Lean uncompiled"}))


if __name__=="__main__":
    main()
