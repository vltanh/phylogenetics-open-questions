"""Generate or verify an independent literal Palomar replay.

This is a source-alignment check, not Lean elaboration or a kernel check.
Each canonical theorem is independently restated in Challenge and replayed
in Solution; no implementation module is imported by either file.
"""
from pathlib import Path
import argparse
import json
import re

ROOT=Path(__file__).resolve().parents[1]
MODULES=["Feature","Calibration","Recognition","Caterpillar","Mean"]
NS="ApartmentGeodesicsChallenge"


def prepare():
    texts=[]
    targets=[]
    manifest=[]
    challenges=[]
    starts=re.compile(r"^(?:theorem |def |noncomputable def |abbrev |inductive |structure |end )",re.M)
    for module in MODULES:
        raw=(ROOT/"ApartmentGeodesics"/(module+".lean")).read_text()
        raw=re.sub(r"^import .*\n", "",raw,flags=re.M)
        raw=raw.replace("namespace ApartmentGeodesics","namespace "+NS)
        raw=raw.replace("end ApartmentGeodesics","end "+NS)
        texts.append(raw)
        positions=list(starts.finditer(raw))
        challenge=raw
        replacements=[]
        for j,m in enumerate(positions):
            if not raw[m.start():].startswith("theorem "):
                continue
            end=positions[j+1].start() if j+1<len(positions) else len(raw)
            chunk=raw[m.start():end]
            header,body=chunk.split(":= by",1)
            name=re.match(r"theorem\s+([^\s{(]+)",header).group(1)
            qname=NS+"."+name
            targets.append(qname)
            manifest.append({"name":name,"module":module,
                             "signature":" ".join(header.split())})
            replacements.append((m.start(),end,header+":= by\n  sorry\n\n"))
        for a,b,v in reversed(replacements):
            challenge=challenge[:a]+v+challenge[b:]
        challenges.append(challenge)
    if len(targets)!=len(set(targets)):
        raise ValueError("Duplicate theorem targets")
    prefix="import Mathlib\n\n/- Generated independent source replay. Lean has not been compiled. -/\n"
    out={
      ROOT/"palomar/ApartmentGeodesics/Solution.lean":prefix+"\n".join(texts),
      ROOT/"palomar/ApartmentGeodesics/Challenge.lean":prefix+"\n".join(challenges),
      ROOT/"palomar/ApartmentGeodesics/comparator.json":json.dumps({
        "challenge_module":"ApartmentGeodesics.Challenge",
        "solution_module":"ApartmentGeodesics.Solution",
        "theorem_names":targets,"definition_names":[],
        "permitted_axioms":["propext","Quot.sound","Classical.choice"],
        "enable_nanoda":True},indent=2)+"\n",
      ROOT/"palomar/ApartmentGeodesics/targets.json":json.dumps(manifest,indent=2)+"\n",
      ROOT/"scripts/Audit.lean":"import ApartmentGeodesics.Feature\nimport ApartmentGeodesics.Calibration\nimport ApartmentGeodesics.Recognition\nimport ApartmentGeodesics.Caterpillar\nimport ApartmentGeodesics.Mean\n\n"+"\n".join(
        "#print axioms ApartmentGeodesics."+x["name"] for x in manifest)+"\n"
    }
    return out,targets


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    out,targets=prepare()
    for path,text in out.items():
        if args.check:
            assert path.read_text()==text, "Source drift: "+str(path)
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(text)
    # Reject proof holes or added axioms in canonical source and replay.
    for path in [*(ROOT/"ApartmentGeodesics").glob("*.lean"),
                 ROOT/"palomar/ApartmentGeodesics/Solution.lean"]:
        code=path.read_text()
        code=re.sub(r"/-[\s\S]*?-/","",code)
        code=re.sub(r"--[^\n]*","",code)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b",code), str(path)
    print(json.dumps({"status":"source alignment PASS","targets":len(targets),
                      "lean_compiled":False,"kernel_checked":False}))


if __name__=="__main__":main()
