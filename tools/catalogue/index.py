#!/usr/bin/env python3
"""Read-only catalogue statistics and cross-linked JSON index."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path

from model import current, load


def summarize(data):
    result = {
        "counts": {key: len(rows) for key, rows in data.items()},
        "question_status": Counter(q["status"] for q in data["questions"].values()),
        "question_status_basis": Counter(q["status_basis"]["type"] for q in data["questions"].values()),
        "answer_origin": Counter(a["origin"] for a in data["answers"].values()),
        "answer_status": Counter(a["status"] for a in data["answers"].values()),
        "relationships": Counter(r["type"] for r in data["relationships"].values()),
        "formalization_targets": Counter(f["target_type"] for f in data["formalizations"].values()),
        "assessments": Counter(),
    }
    for group in ("reviews", "verifications"):
        for record in data[group].values():
            verifier = record["verifier_id"]
            state = "current" if current(data, record) and data["permissions"][verifier]["active"] else "historical"
            key = " / ".join((record["type"], data["contributors"][verifier]["type"], record["outcome"], state))
            result["assessments"][key] += 1
    return result


def build_index(data):
    links = defaultdict(list)
    for rel in data["relationships"].values():
        links["question", rel["question_id"], "relationship_ids"].append(rel["id"])
        links["answer", rel["answer_id"], "relationship_ids"].append(rel["id"])
    for f in data["formalizations"].values():
        links[f["target_type"], f["target_id"], "formalization_ids"].append(f["id"])
    index = dict(data)
    for key in ("question", "answer"):
        collection = key + "s"
        index[collection] = {
            rid: {
                **record,
                **{field: sorted(links[key, rid, field]) for field in ("relationship_ids", "formalization_ids")},
            }
            for rid, record in data[collection].items()
        }
    return index


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Write the full JSON index to this path")
    args = parser.parse_args()
    data = load()
    if args.output is None:
        print(json.dumps(summarize(data), indent=2, sort_keys=True))
    else:
        args.output.write_text(json.dumps(build_index(data), ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
