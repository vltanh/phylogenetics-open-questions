#!/usr/bin/env python3
"""Reproduce the independent model definitions and exact theorem interfaces.

Only three supporting lemmas proving well-definedness of the unordered-tree
cherry observable accompany definitions. No target theorem proof is copied.
Use --check for a read-only exact comparison.
"""
from pathlib import Path
import argparse
import json
import re

ROOT=Path(__file__).resolve().parents[1]
MODULES=["Graph","Trees","Trace","Contraction","Distances","Routing","Testing","Quartet"]
if (ROOT/"RareRoute/BitLaw.lean").exists():
    MODULES.insert(MODULES.index("Testing"),"BitLaw")
SUPPORT={"Trees":{"same_leafLabel","topPair_swap","same_cherries"}}
START=re.compile(r"^ *(?:(?:noncomputable )?(?:def|abbrev)|inductive|instance|theorem|lemma|namespace|end|variable|open|import|noncomputable section|section)\b",re.M)
NAME=re.compile(r"^ *(?:theorem|lemma)\s+([^\s({:]+)")


def blocks(text):
    starts=list(START.finditer(text))
    return [text[m.start():starts[i+1].start() if i+1<len(starts) else len(text)]
            for i,m in enumerate(starts)]


def generate():
    targets=json.loads((ROOT/"scripts/targets.json").read_text())
    contents={m:(ROOT/f"RareRoute/{m}.lean").read_text() for m in MODULES}
    defs=[]
    headers={}
    for mod in MODULES:
        defs.append(f"\n-- Definitions from RareRoute/{mod}.lean\n")
        for block in blocks(contents[mod]):
            stripped=block.lstrip()
            theorem=NAME.match(block)
            if theorem:
                name=theorem.group(1)
                headers[(mod,name)]=block.split(":=",1)[0].strip()
                if name in SUPPORT.get(mod,set()):
                    defs.append(block.rstrip()+"\n")
            elif not stripped.startswith("import "):
                defs.append(block.rstrip()+"\n")
    prefix="\nnamespace RareRouteChallenge\n\nopen RareRoute RareRoute.Graph RareRoute.MTree RareRoute.Quartet RareRoute.BitLaw\nvariable {k : ℕ}\n\n"
    ch=["import Mathlib\n\n/-! Independent Challenge: only model definitions and elementary\nwell-definedness proofs are copied. Each target below is intentionally open. -/\n\n",
        "-- BEGIN SHARED DEFINITIONS\n",*defs,"-- END SHARED DEFINITIONS\n",prefix]
    sol=["import RareRoute.Main\n\n/-! Exact Challenge interfaces, proved from the source-reviewed library.\nThis file has not been compiled. -/\n",prefix]
    for t in targets:
        header=headers[(t["module"],t["name"])]
        header=re.sub(r"^(theorem|lemma)\s+"+re.escape(t["name"])+r"\b",
                      "theorem "+t["name"],header)
        note=f"/-- {t['source']}. -/\n"
        ch.extend([note,header," := by\n  sorry\n\n"])
        sol.extend([note,header," := by\n  apply "+t["namespace"]+"."+t["name"]+" <;> assumption\n\n"])
    ch.append("end RareRouteChallenge\n")
    sol.append("end RareRouteChallenge\n")
    comparator={"challenge_module":"RareRoute.Challenge","solution_module":"RareRoute.Solution",
                "theorem_names":["RareRouteChallenge."+t["name"] for t in targets],
                "definition_names":[],"permitted_axioms":["propext","Quot.sound","Classical.choice"],
                "enable_nanoda":True}
    audit="import RareRoute.Main\n\n"+"\n".join("#print axioms "+t["namespace"]+"."+t["name"] for t in targets)+"\n"
    return {ROOT/"palomar/RareRoute/Challenge.lean":"".join(ch),
            ROOT/"palomar/RareRoute/Solution.lean":"".join(sol),
            ROOT/"palomar/RareRoute/comparator.json":json.dumps(comparator,indent=2)+"\n",
            ROOT/"scripts/Audit.lean":audit}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    for path,text in generate().items():
        if args.check:
            assert path.read_text()==text, f"stale generated file: {path}"
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(text)
    targets=json.loads((ROOT/"scripts/targets.json").read_text())
    print(json.dumps({"independent_targets":len(targets),
                      "copied_model_modules":MODULES,"mode":"check" if args.check else "write"}))


if __name__=="__main__":
    main()
