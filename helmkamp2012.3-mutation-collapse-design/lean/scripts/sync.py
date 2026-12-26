#!/usr/bin/env python3
"""Generate and source-check independent Mathlib-only Palomar files."""
from pathlib import Path
import argparse
import hashlib
import json
import re

LEAN = Path(__file__).resolve().parents[1]
LIB = LEAN / "MutationCollapse"
PAL = LEAN / "palomar/MutationCollapse"
MODULES = ["Defs", "Law", "Bounds", "Allocation"]
NS = "MutationCollapseChallenge"


def body(module):
    data = (LIB / (module + ".lean")).read_text()
    return data.split("namespace MutationCollapse\n", 1)[1].rsplit("end MutationCollapse", 1)[0].strip()


def headers(text):
    return re.findall(r"(?ms)^theorem (\w+)\s*(.*?)(?=\s*:=)", text)


def products():
    defs = body("Defs")
    proofbody = "\n\n".join(body(m) for m in MODULES[1:])
    found = headers(proofbody)
    top = "import Mathlib\n\nset_option autoImplicit false\nset_option maxHeartbeats 1000000\nopen scoped BigOperators\nopen MeasureTheory Finset\n\nnamespace " + NS + "\n\n"
    definition_block = "-- BEGIN SHARED DEFINITIONS\n" + defs + "\n-- END SHARED DEFINITIONS\n\n"
    challenge = top + definition_block + "\n\n".join("theorem " + name + " " + header.rstrip() + " := by\n  sorry" for name, header in found) + "\n\nend " + NS + "\n"
    solution = top + definition_block + proofbody + "\n\nend " + NS + "\n"
    definitions = re.findall(r"(?m)^(?:noncomputable )?def (\w+)", defs)
    comparator = {"challenge_module":"MutationCollapse.Challenge", "solution_module":"MutationCollapse.Solution",
                  "theorem_names":[NS+"."+name for name,_ in found],
                  "definition_names":[NS+"."+name for name in definitions],
                  "permitted_axioms":["propext","Quot.sound","Classical.choice"],"enable_nanoda":True}
    return challenge, solution, comparator


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    challenge,solution,comparator=products()
    generated={"Challenge.lean":challenge,"Solution.lean":solution,
               "comparator.json":json.dumps(comparator,indent=2)+"\n"}
    if args.write:
        for name,text in generated.items(): (PAL/name).write_text(text)
    for name,text in generated.items():
        assert (PAL/name).read_text()==text, "Out of sync: "+name
    assert headers(challenge)==headers(solution)
    assert len(headers(challenge))==27
    for f in list(LIB.glob("*.lean"))+[PAL/"Solution.lean"]:
        text=f.read_text()
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",text), str(f)
    assert len(re.findall(r"\bsorry\b",challenge))==27
    assert "import MutationCollapse" not in solution+challenge
    payload={"status":"passed","targets":len(headers(challenge)),
             "definitions":len(comparator["definition_names"]),
             "solution_sha256":hashlib.sha256(solution.encode()).hexdigest(),
             "compilation_run":False,"kernel_run":False,"comparator_run":False}
    (LEAN.parent/"checks/source-audit.json").write_text(json.dumps(payload,indent=2)+"\n")
    print(json.dumps(payload,indent=2))


if __name__=="__main__": main()
