#!/usr/bin/env python3
"""Validate catalogue structure and assessment permissions, not mathematics."""
import json
from pathlib import PurePosixPath
from jsonschema import Draft202012Validator, FormatChecker
from model import ROOT, COLLECTIONS, load, current, target_bundle, derived_status

def validate():
    data = load()
    for directory, kind in COLLECTIONS.items():
        schema = json.loads((ROOT/"schemas"/f"{kind}.schema.json").read_text())
        validator = Draft202012Validator(schema,format_checker=FormatChecker())
        for record in data[directory].values():
            validator.validate(record)
    def require(cond, msg):
        if not cond: raise ValueError(msg)
    def check_package(row):
        path = row.get("legacy", {}).get("package_path")
        if path is None:
            return
        parts = PurePosixPath(path).parts
        require(parts[:2] == ("answers", "packages") and ".." not in parts and
                (ROOT / path).is_dir() and (ROOT / path).resolve().is_relative_to(ROOT / "answers/packages"),
                f"Invalid local package: {row['id']} / {path}")

    ids=set(data["contributors"])
    for group in ("questions","answers","formalizations"):
        for row in data[group].values():
            require(set(row.get("contributors",[])+row.get("authors",[]) if group=="answers" else row.get("contributors",[])) <= ids, f"unknown contributor: {row['id']}")
    for q in data["questions"].values():
        if q["source"].get("type") == "original":
            require(all(data["contributors"].get(cid, {}).get("type") == "human" for cid in q["source"]["author_ids"]),
                    f"Original question requires registered human authors: {q['id']}")
        require(set(q["related_questions"]) <= data["questions"].keys(),f"unknown related question: {q['id']}")
        if q["status_basis"]["type"]=="derived": require(q["status"]==derived_status(data,q["id"]),f"derived status mismatch: {q['id']}")
    for a in data["answers"].values():
        check_package(a)
        require(set(a["dependencies"]) <= data["answers"].keys(),f"unknown answer dependency: {a['id']}")
        require(a["id"] not in a["dependencies"],f"self dependency: {a['id']}")
    for rel in data["relationships"].values():
        require(rel["question_id"] in data["questions"] and rel["answer_id"] in data["answers"],f"dangling relationship: {rel['id']}")
    for f in data["formalizations"].values():
        check_package(f)
        require(f["target_id"] in data[f["target_type"]+"s"],f"dangling formalization: {f['id']}")
    for p in data["permissions"].values():
        require(p["id"]==p["contributor_id"] and p["contributor_id"] in ids and p["authorized_by"] in ids,f"invalid permission: {p['id']}")
        require(data["contributors"][p["authorized_by"]]["type"]=="human",f"nonhuman grant: {p['id']}")
    seen=set(); stale=0
    for group in ("reviews","verifications"):
        for record in data[group].values():
            rid=record["id"]; check=record["type"]; vid=record["verifier_id"]
            require(rid not in seen,f"duplicate assessment: {rid}");seen.add(rid)
            require((check=="mathematical_review")==(group=="reviews"),f"wrong assessment collection: {rid}")
            require(vid in ids and vid in data["permissions"],f"unknown verifier: {rid}")
            permission=data["permissions"][vid]; typ=data["contributors"][vid]["type"]
            require(check in permission["permissions"],f"unauthorized check: {rid}")
            require(record["note"].strip() and all(e.strip() for e in record["evidence"]),f"missing explanation: {rid}")
            machine=check in ("statement_elaboration","kernel_verification")
            require((typ=="machine")==machine,f"wrong verifier type: {rid}")
            require(record["outcome"] in (("passed","failed") if machine else ("passed","minor_discrepancy","substantive_discrepancy")),f"invalid outcome: {rid}")
            bundle=target_bundle(data,check,record["target_id"])
            if check not in ("mathematical_review","answer_fidelity"):
                f=bundle[0]; expect="question" if check in ("question_statement_fidelity","statement_elaboration") else "answer"
                require(f["target_type"]==expect,f"wrong formalization type: {rid}")
            if record["independent"]:
                participants={p for row in bundle for p in row.get("contributors",[])}
                participants.update(p for row in bundle if isinstance(row.get("authors"),list) for p in row["authors"])
                require(vid not in participants,f"self-verification: {rid}")
            if not current(data,record) or not permission["active"]: stale+=1
    print("Catalogue validation passed:",{k:len(v) for k,v in data.items()},"historical/stale assessments:",stale)

if __name__=="__main__": validate()
