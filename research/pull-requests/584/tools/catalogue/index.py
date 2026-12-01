#!/usr/bin/env python3
"""Read-only catalogue statistics, preserving independent dimensions."""
from collections import Counter
import json
from model import load,current

def summarize():
    d=load()
    result={"counts":{k:len(v) for k,v in d.items()}, "question_status":dict(Counter(q["status"] for q in d["questions"].values())), "question_status_basis":dict(Counter(q["status_basis"]["type"] for q in d["questions"].values())), "answer_origin":dict(Counter(a["origin"] for a in d["answers"].values())), "answer_status":dict(Counter(a["status"] for a in d["answers"].values())), "relationships":dict(Counter(r["type"] for r in d["relationships"].values())), "formalization_targets":dict(Counter(f["target_type"] for f in d["formalizations"].values())), "assessments":{}}
    for rec in list(d["reviews"].values())+list(d["verifications"].values()):
        typ=d["contributors"][rec["verifier_id"]]["type"]
        key=" / ".join((rec["type"],typ,rec["outcome"],"current" if current(d,rec) and d["permissions"][rec["verifier_id"]]["active"] else "historical"))
        result["assessments"][key]=result["assessments"].get(key,0)+1
    print(json.dumps(result,indent=2,sort_keys=True))
if __name__=="__main__": summarize()
