#!/usr/bin/env python3
"""Generate independent model definitions and exactly matching interfaces.

No implementation theorem proof is copied into Challenge. Proof terms inside
definitions are part of the model, and no definition contains an admission.
"""
from pathlib import Path
import argparse,json,re

ROOT=Path(__file__).resolve().parents[1]
MODULES=["Kernel","Spectrum","Recovery","History","Hybrid","Assembly",
         "SequenceRecurrence","SequenceObservation","SequenceLaplace"]
START=re.compile(r"^(?:@\[[^\n]+\]\n)?[ \t]*(?:(?:noncomputable )?(?:def|abbrev)|structure|inductive|instance|theorem|lemma|namespace|end|variable|open|import|noncomputable section|section)\b",re.M)
NAME=re.compile(r"^ *(?:theorem|lemma)\s+([^\s({:]+)")

def strip_comments(text):
    """Discard copied docs, including docs whose following theorem is omitted."""
    out=[];i=depth=0
    while i<len(text):
        if text.startswith('/-',i):
            if depth==0:out.append(' ')
            depth+=1;i+=2
        elif depth and text.startswith('-/',i):
            depth-=1;i+=2
        elif depth:
            if text[i]=='\n':out.append('\n')
            i+=1
        elif text.startswith('--',i):
            end=text.find('\n',i);i=len(text) if end<0 else end
        else:out.append(text[i]);i+=1
    assert depth==0
    return ''.join(out).strip()

def blocks(text):
    starts=list(START.finditer(text))
    return [text[m.start():starts[i+1].start() if i+1<len(starts) else len(text)]
            for i,m in enumerate(starts)]

def explicit_arguments(header):
    rest=re.sub(r"^(?:theorem|lemma)\s+[^\s({:]+","",header)
    args=[];i=0
    while i<len(rest):
        ch=rest[i]
        if ch.isspace():i+=1;continue
        if ch==":":break
        if ch not in "({[":raise ValueError(rest[i:i+100])
        begin=i;stack=[{"(":")","{":"}","[":"]"}[ch]];i+=1
        while stack:
            if rest[i] in "({[":stack.append({"(":")","{":"}","[":"]"}[rest[i]])
            elif rest[i]==stack[-1]:stack.pop()
            i+=1
        if ch=="(":
            names=rest[begin+1:i-1].split(":",1)[0].strip().split()
            args.extend(names)
    return " ".join(args)

def generate():
    targets=json.loads((ROOT/"scripts/targets.json").read_text())
    headers={};defs=[]
    for module in MODULES:
        defs.append(f"\nnoncomputable section {module}Model\n")
        for block in blocks((ROOT/f"SpectralRecovery/{module}.lean").read_text()):
            stripped=block.lstrip()
            theorem=NAME.match(block)
            if theorem:
                headers[(module,theorem.group(1))]=block.split(":=",1)[0].strip()
            elif not stripped.startswith(("import ","noncomputable section")):
                defs.append(strip_comments(block)+"\n")
        defs.append(f"end {module}Model\n")
    prefix="""\nnamespace SpectralRecoveryChallenge

open SpectralRecovery SpectralRecovery.Kernel SpectralRecovery.History SpectralRecovery.Hybrid
open SpectralRecovery.Sequence
open scoped BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]

"""
    challenge=["import Mathlib\n\n/-! Independent Challenge. Only model definitions are copied.\nTarget holes below are intentional. -/\n\n-- BEGIN SHARED DEFINITIONS\n",*defs,
               "-- END SHARED DEFINITIONS\n",prefix]
    solution=["import SpectralRecovery.Main\n\n/-! Exact Challenge interfaces. Source-reviewed; not compiled. -/\n",prefix]
    for t in targets:
        h=headers[(t["module"],t["name"])]
        h=re.sub(r"^(theorem|lemma)\s+"+re.escape(t["name"])+r"\b","theorem "+t["name"],h)
        note=f"/-- {t['source']}. -/\n"
        challenge.extend([note,h," := by\n  sorry\n\n"])
        solution.extend([note,h," := by\n  exact "+t["namespace"]+"."+t["name"]+" "+explicit_arguments(h)+"\n\n"])
    challenge.append("end SpectralRecoveryChallenge\n")
    solution.append("end SpectralRecoveryChallenge\n")
    comparator={"challenge_module":"SpectralRecovery.Challenge","solution_module":"SpectralRecovery.Solution",
                "theorem_names":["SpectralRecoveryChallenge."+t["name"] for t in targets],
                "definition_names":[],"permitted_axioms":["propext","Quot.sound","Classical.choice"],"enable_nanoda":True}
    audit="import SpectralRecovery.Main\n\n"+"\n".join("#print axioms "+t["namespace"]+"."+t["name"] for t in targets)+"\n"
    return {ROOT/"palomar/SpectralRecovery/Challenge.lean":"".join(challenge),
            ROOT/"palomar/SpectralRecovery/Solution.lean":"".join(solution),
            ROOT/"palomar/SpectralRecovery/comparator.json":json.dumps(comparator,indent=2)+"\n",
            ROOT/"scripts/Audit.lean":audit}

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--check",action="store_true");args=parser.parse_args()
    for path,text in generate().items():
        if args.check:assert path.read_text()==text,f"Stale generated file: {path}"
        else:path.write_text(text)
    targets=json.loads((ROOT/"scripts/targets.json").read_text())
    print(json.dumps({"independent_targets":len(targets),"mode":"check" if args.check else "write"}))

if __name__=="__main__":main()
