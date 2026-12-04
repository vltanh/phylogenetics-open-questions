#!/usr/bin/env python3
"""Reproduce the Challenge and Solution theorem interfaces.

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
START=re.compile(r"^ *(?:(?:noncomputable )?(?:def|abbrev)|inductive|instance|theorem|lemma|namespace|end|variable|open|import|noncomputable section|section)\b",re.M)
NAME=re.compile(r"^ *(?:theorem|lemma)\s+([^\s({:]+)")


def blocks(text):
    starts=list(START.finditer(text))
    return [text[m.start():starts[i+1].start() if i+1<len(starts) else len(text)]
            for i,m in enumerate(starts)]


def generate():
    targets=json.loads((ROOT/"scripts/targets.json").read_text())
    contents={m:(ROOT/f"RareRoute/{m}.lean").read_text() for m in MODULES}
    headers={}
    for mod in MODULES:
        for block in blocks(contents[mod]):
            theorem=NAME.match(block)
            if theorem:
                headers[(mod,theorem.group(1))]=block.split(":=",1)[0].strip()
    prefix="\nnamespace RareRouteChallenge\n\nopen RareRoute RareRoute.Graph RareRoute.MTree RareRoute.Quartet RareRoute.BitLaw\nvariable {k : ℕ}\n\n"
    ch=["import RareRoute.Model\n\n/-! The Challenge imports the shared model definitions. "
        "Each target below is intentionally open. -/\n",prefix]
    sol=["import RareRoute.Main\n\n/-! Exact Challenge interfaces, proved from the Lean library.\n-/\n",prefix]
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
                "external_kernels":{"nanoda":["nanoda_bin"],
                                    "con-ron":["con-ron","--verified","--jobs=1"]}}
    return {ROOT/"palomar/RareRoute/Challenge.lean":"".join(ch),
            ROOT/"palomar/RareRoute/Solution.lean":"".join(sol),
            ROOT/"palomar/RareRoute/comparator.json":json.dumps(comparator,indent=2)+"\n"}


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
