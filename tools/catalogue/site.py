#!/usr/bin/env python3
"""Write the question data that the Formal Phylogenetics site reads from this repository.

    python tools/catalogue/site.py                         write site/questions/
    python tools/catalogue/site.py --check                 fail when site/questions/ is out of date
    python tools/catalogue/site.py --snapshot <site>       also write the site's copy, <site>/data/questions/

site/questions/<hub>.json gives each paper of the hub its questions in order, each with where the
paper poses it, its status, what is known now and the works that settle or advance it, a draft of
this repository named as one. site/questions/answered.json gives each paper the questions of other
papers that it answers. The site reads these files from GitHub and falls back on its copy.
"""
import argparse
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

from model import ROOT, Derived, load
from papers import load_papers

REPOSITORY = "https://github.com/vltanh/phylogenetics-open-questions"
ORDER = ("resolution", "partial_answer", "correction", "alternative_proof", "extension")


def as_text(obj):
    """An item to a line, a short list of plain values kept on its line, as the site's other data."""
    text = json.dumps(obj, ensure_ascii=False, indent=1)
    return re.sub(r"\[\s*((?:[^\[\]{}\s][^\[\]{}]*?)?)\s*\]", lambda m: "[" + re.sub(r",\s+", ", ", m.group(1)) + "]", text) + "\n"


def works(answer, rel, papers, check):
    """The works an answer rests on, as the site lists them under a question."""
    out = []
    for source in answer["sources"]:
        if "paper" in source:
            p = papers[source["paper"]]
            cited = {"title": p["title"], "url": p["url"], "authors": p["authors"], "year": str(p["year"])}
        else:
            c = source["citation"]
            cited = {"title": c["title"], "url": c["url"], "authors": c.get("authors"), "year": str(c.get("year") or "")}
        out.append({**cited, "shows": source.get("shows")})
    if "package" in answer:
        out.append({"title": answer["title"], "url": f"{REPOSITORY}/tree/main/{answer['package']}",
                    "shows": answer["statement"], "draft": True})
    return [{k: v for k, v in {**w, "relation": rel["type"], "check": check}.items() if v} for w in out]


def number(qid):
    return int(qid.rsplit(".", 1)[1])


def build(data, papers):
    derived = Derived(data)
    posed = defaultdict(list)
    for q in data["questions"].values():
        if "paper" in q["source"]:
            posed[q["source"]["paper"]].append(q)
    by_hub = defaultdict(dict)
    for pid in sorted(papers, key=lambda pid: (papers[pid]["repo"], papers[pid]["family_id"], papers[pid]["order"])):
        p = papers[pid]
        by_hub.setdefault(p["repo"], {})  # every hub gets its file, with or without questions
        if not posed[pid]:
            continue
        entries = []
        for q in sorted(posed[pid], key=lambda q: number(q["id"])):
            counted = sorted((r for r in derived.links[q["id"]] if derived.counts(r)), key=lambda r: ORDER.index(r["type"]))
            listed, seen = [], set()
            for rel in counted:
                for w in works(data["answers"][rel["answer_id"]], rel, papers, derived.check[rel["id"]]):
                    if w["url"] not in seen:
                        seen.add(w["url"])
                        listed.append(w)
            status = derived.status(q["id"])
            entries.append({k: v for k, v in {
                "id": q["id"], "text": q["statement"], "kind": q["kind"],
                "tag": "problem" if q["source"]["part"] == "open_problem" else "direction",
                "state": None if status == "open" else status, "at": q["source"]["location"],
                "answer": q.get("known"), "by": listed}.items() if v})
        by_hub[p["repo"]][f"{p['repo']}/{pid}"] = entries

    answered = defaultdict(list)
    for rel in data["relationships"].values():
        if not derived.counts(rel):
            continue
        q = data["questions"][rel["question_id"]]
        poser = q["source"].get("paper")
        for source in data["answers"][rel["answer_id"]]["sources"]:
            pid = source.get("paper")
            if pid and pid != poser:
                answered[f"{papers[pid]['repo']}/{pid}"].append({
                    "id": q["id"], "type": rel["type"], "text": q["statement"],
                    **({"paper": f"{papers[poser]['repo']}/{poser}"} if poser else {})})
    answered = {key: sorted({json.dumps(x, sort_keys=True): x for x in rows}.values(), key=lambda x: x["id"])
                for key, rows in sorted(answered.items())}
    return by_hub, answered


def files(data, papers):
    by_hub, answered = build(data, papers)
    out = {f"{repo}.json": as_text(rows) for repo, rows in by_hub.items()}
    out["answered.json"] = as_text(answered)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true", help="fail when site/questions/ is out of date")
    parser.add_argument("--snapshot", type=Path, help="the site's checkout, to write its copy of the files too")
    args = parser.parse_args()
    target = ROOT / "site" / "questions"
    wanted = files(load(), load_papers())
    present = {p.name for p in target.glob("*.json")} if target.is_dir() else set()
    stale = sorted(name for name, text in wanted.items()
                   if not (target / name).exists() or (target / name).read_text(encoding="utf-8") != text)
    stale += sorted(present - wanted.keys())
    if args.check:
        if stale:
            sys.exit("site/questions/ is out of date: " + ", ".join(stale) + ". Run python tools/catalogue/site.py.")
        print("site/questions/ is up to date")
        return
    for directory in [target] + ([args.snapshot / "data" / "questions"] if args.snapshot else []):
        directory.mkdir(parents=True, exist_ok=True)
        for name, text in wanted.items():
            (directory / name).write_text(text, encoding="utf-8")
        for extra in sorted({p.name for p in directory.glob("*.json")} - wanted.keys()):
            (directory / extra).unlink()
        print("wrote", directory)


if __name__ == "__main__":
    main()
