"""Shared catalogue loader and revision fingerprints."""
import hashlib
import json
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
COLLECTIONS = {"questions":"question","answers":"answer","relationships":"relationship","formalizations":"formalization","contributors":"contributor","permissions":"permission","reviews":"assessment","verifications":"assessment"}
def load(root=ROOT):
    data = {}
    for directory, kind in COLLECTIONS.items():
        rows = {}
        for p in sorted((root / directory).glob("*.json")):
            raw = json.loads(p.read_text(encoding="utf-8"))
            for record in raw if isinstance(raw,list) else [raw]:
                if record["id"] in rows:
                    raise ValueError(f"duplicate {directory} ID {record['id']}")
                rows[record["id"]] = record
        data[directory] = rows
    return data

def semantic_question(q):
    return {k:v for k,v in q.items() if k not in ("status","status_basis")}

def target_bundle(data, check, target_id):
    if check == "mathematical_review":
        return [data["answers"][target_id]]
    if check == "answer_fidelity":
        rel = data["relationships"][target_id]
        return [rel, semantic_question(data["questions"][rel["question_id"]]), data["answers"][rel["answer_id"]]]
    f = data["formalizations"][target_id]
    target = data[f["target_type"]+"s"][f["target_id"]]
    return [f,semantic_question(target) if f["target_type"]=="question" else target]

def fingerprint(data, check, target_id):
    return hashlib.sha256(json.dumps(target_bundle(data,check,target_id),sort_keys=True,separators=(",",":"),ensure_ascii=False).encode()).hexdigest()

def current(data, record):
    return record["revision"]["target_sha256"] == fingerprint(data,record["type"],record["target_id"])

def positive_fidelity(data, rel_id):
    records = [r for r in data["verifications"].values() if r["type"]=="answer_fidelity" and r["target_id"]==rel_id and r["independent"] and current(data,r) and data["permissions"].get(r["verifier_id"],{}).get("active",False)]
    return any(r["outcome"] in ("passed","minor_discrepancy") for r in records) and not any(r["outcome"]=="substantive_discrepancy" for r in records)

def derived_status(data,qid):
    relevant = [r for r in data["relationships"].values() if r["question_id"]==qid and positive_fidelity(data,r["id"]) and data["answers"][r["answer_id"]]["status"] in ("established","claimed")]
    resolutions = [data["answers"][r["answer_id"]]["status"] for r in relevant if r["type"]=="resolution"]
    if "established" in resolutions: return "solved"
    if "claimed" in resolutions: return "claimed"
    if any(r["type"]=="partial_answer" for r in relevant): return "partial"
    return "open"
