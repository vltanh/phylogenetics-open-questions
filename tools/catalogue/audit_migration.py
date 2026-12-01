#!/usr/bin/env python3
"""Check the historical import against its pinned legacy tables; no new reviews."""
import json
import subprocess
from collections import Counter
from model import ROOT, load

def require(ok, message):
    if not ok:
        raise ValueError(message)

def main():
    d=load()
    report=json.loads((ROOT/"tools/catalogue/migration-report.json").read_text())
    base=report["source_commit"]
    # The compatibility source is the pinned migration snapshot, not a live TSV.
    def old(path):
        s=subprocess.check_output(["git","show",f"{base}:{path}"],cwd=ROOT,text=True)
        lines=s.split("\n")
        header=lines[0].split("\t")
        rows=[line.rstrip("\r").split("\t") for line in lines[1:] if line]
        require(all(len(row)==len(header) for row in rows),f"malformed legacy row in {path}")
        return [dict(zip(header,row)) for row in rows]
    questions=old("questions.tsv")
    packages=old("drafts.tsv")
    projects=old("research/pull-requests/lean-build-audit.tsv")
    require({q["id"] for q in questions} <= d["questions"].keys(),"missing source question")
    for q in questions:
        rec=d["questions"][q["id"]]
        require(rec["statement"]==q["question"],f"statement changed: {q['id']}")
        require(rec["status"]==q["status"],f"legacy status changed: {q['id']}")
        require(all(rec["legacy"][k]==q[k] for k in ("known","drafts","works")),f"provenance lost: {q['id']}")
    imported={a["legacy"].get("path") for a in d["answers"].values() if "legacy" in a}
    require({p["Directory"] for p in packages} <= imported,"missing indexed package")
    mapped={f.get("legacy",{}).get("project") for f in d["formalizations"].values()}
    require({p["Lake project"] for p in projects} <= mapped,"missing audit project")
    for k in ("questions","answers","relationships","formalizations"):
        require(len(d[k])==report["counts"][k],f"count mismatch: {k}")
    require(dict(Counter(q["status"] for q in d["questions"].values()))==report["counts"]["question_status"],"status counts differ")
    require(not d["reviews"] and not d["verifications"],"initial migration should not invent assessments")
    original=subprocess.check_output(["git","rev-parse",f"{base}:drafts"],cwd=ROOT,text=True).strip()
    mirror=subprocess.check_output(["git","rev-parse","HEAD:answers/packages"],cwd=ROOT,text=True).strip()
    require(original==mirror,"package subtree changed during import")
    print("Historical import checked:",report["counts"])
if __name__=="__main__":
    main()
