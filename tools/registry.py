#!/usr/bin/env python3
"""Validate and index the JSON registry; non-destructively import a pinned legacy snapshot."""
import argparse
import csv
import io
import html
import posixpath
import json
import re
import subprocess
from pathlib import Path, PurePosixPath

from jsonschema import Draft202012Validator, FormatChecker

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/vltanh/phylogenetics-open-questions"
CHECKS = ("lean_build", "axiom_audit", "comparator", "independent_checks", "statement_fidelity")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def dump(value):
    return json.dumps(value, ensure_ascii=False, indent=2) + "\n"


def validators(root):
    result = {}
    for key in ("question", "answer", "contributors"):
        s = load(root / "schemas" / f"{key}.schema.json")
        Draft202012Validator.check_schema(s)
        result[key] = Draft202012Validator(s, format_checker=FormatChecker())
    return result


def check_schema(v, record, path):
    errors = sorted(v.iter_errors(record), key=lambda e: str(e.path))
    require(not errors, f"{path}: " + "; ".join(f"{list(e.path)} {e.message}" for e in errors[:4]))


def local_path(base, relative):
    p = PurePosixPath(relative)
    require(not p.is_absolute() and ".." not in p.parts and "\\" not in relative, f"unsafe local path: {relative}")
    require((base / p).exists(), f"missing local path: {base / p}")
    require((base / p).resolve().is_relative_to(base.resolve()), f"path escapes package: {relative}")


def read_registry(root):
    v = validators(root)
    reg = load(root / "contributors.json")
    check_schema(v["contributors"], reg, "contributors.json")
    people = {p["id"]: p for p in reg["contributors"]}
    require(len(people) == len(reg["contributors"]), "duplicate contributor IDs")
    questions, answers = {}, {}

    def known(ids, where):
        require(set(ids) <= people.keys(), f"{where}: unknown contributor IDs {set(ids) - people.keys()}")

    def credits(items, where):
        known([c["id"] for c in items], where)
        require(len({c["id"] for c in items}) == len(items), f"{where}: duplicate credit IDs")
        require(all(c["roles"] for c in items), f"{where}: credit roles required")

    def persons(items, where):
        known([a["contributor"] for a in items if "contributor" in a], where)

    for path in sorted((root / "questions").glob("*/question.json")):
        q = load(path)
        check_schema(v["question"], q, path)
        qid = q["id"]
        require(qid == path.parent.name and qid not in questions, f"{path}: invalid or duplicate question ID")
        credits(q["contributors"], path)
        require(q["contributors"] or "legacy" in q, f"{path}: responsible contributor required")
        if q["origin"]["type"] == "original":
            persons(q["origin"]["authors"], path)
        for f in q["formalizations"]:
            credits(f["contributors"], path)
            if f["location"]["type"] == "local":
                local_path(path.parent, f["location"]["path"])
            evidence(f["fidelity"], path)
        questions[qid] = q
    require(questions, "no question records: run import-legacy or contribute a question first")
    for path in sorted((root / "questions").glob("*/answers/*/answer.json")):
        a = load(path)
        check_schema(v["answer"], a, path)
        qid, aid = path.parent.parent.parent.name, path.parent.name
        require((qid, aid) == (a["question_id"], a["id"]) and qid in questions, f"{path}: invalid question or answer ID")
        require((qid, aid) not in answers, f"{path}: duplicate answer")
        known(a["claimants"], path)
        persons(a["authors"], path)
        persons(a["review"]["reviewers"], path)
        credits(a["contributors"], path)
        require(set(a["claimants"]) <= {c["id"] for c in a["contributors"]}, f"{path}: claimant credit required")
        require(set(a["settles"]) | set(a["advances"]) <= questions.keys(), f"{path}: unknown question reference")
        require(not set(a["settles"]) & set(a["advances"]), f"{path}: overlapping complete/partial coverage")
        coverage = a["coverage"]
        require((qid in a["settles"]) == (coverage == "complete"), f"{path}: inconsistent complete coverage")
        require((qid in a["advances"]) == (coverage == "partial"), f"{path}: inconsistent partial coverage")
        require(coverage != "not-an-answer" or not (a["settles"] or a["advances"]), f"{path}: non-answer cannot resolve questions")
        require(coverage != "unclassified" or "legacy" in a, f"{path}: unclassified is reserved for legacy imports")
        if a["kind"] == "formalization":
            require(coverage == "not-an-answer", f"{path}: statement-only formalization is not an answer")
        for c in a["verification"].values():
            evidence(c, path)
        require(a["review"]["state"] != "reviewed" or a["review"]["reviewers"], f"{path}: named human reviewers required")
        for l in a["locations"]:
            if l["type"] == "registry-path":
                require("legacy" in a and l["path"].startswith("questions/"), f"{path}: registry-path is reserved for shared legacy payloads")
                local_path(root, l["path"])
        local = [l for l in a["locations"] if l["type"] == "local"]
        if local:
            require(a["claimants"] and (a["authors"] or "legacy" in a), f"{path}: local contribution requires claimants and authors")
            for f in ("README.md", "VERIFICATION.md"):
                require((path.parent / f).is_file(), f"{path}: missing {f}")
            for l in local:
                local_path(path.parent, l["path"])
        else:
            require(a["authors"] or "legacy" in a, f"{path}: external authors required")
            require(a["contributors"], f"{path}: external record needs a curator")
        answers[qid, aid] = a
    for path in (root / "questions").glob("*/answers/*"):
        if path.is_dir():
            require((path / "answer.json").is_file(), f"{path}: missing answer.json")
    return people, questions, answers


def evidence(check, path):
    require(check["state"] not in {"passed", "failed", "timeout"} or check["evidence"].strip(), f"{path}: check outcome needs evidence")


def make_index(people, questions, answers):
    links = {qid: [] for qid in questions}
    for (qid, aid), a in answers.items():
        for target in sorted({qid, *a["settles"], *a["advances"]}):
            links[target].append(f"{qid}/{aid}")
    return {"schema_version": 1, "contributors": list(people.values()),
            "questions": [{**q, "path": f"questions/{qid}/question.json", "answer_ids": links[qid]} for qid, q in questions.items()],
            "answers": [{**a, "path": f"questions/{qid}/answers/{aid}/answer.json"} for (qid, aid), a in answers.items()]}



GENERATED = "<!-- Generated by tools/registry.py render. -->"
OLD_GENERATED = "<!-- Generated by tools/scripts/sync_question_directories.py. -->"


def md(value):
    return re.sub(r"([\\\[\]*_\x60])", r"\\\1", html.escape(str(value), quote=False))


def render_pages(root, people, questions, answers):
    index = make_index(people, questions, answers)
    indexed = {f'{a["question_id"]}/{a["id"]}': a for a in index["answers"]}
    count = 0
    for q in index["questions"]:
        directory = root / "questions" / q["id"]
        path = directory / "README.md"
        if path.exists() and not path.read_text(encoding="utf-8").startswith((GENERATED, OLD_GENERATED)):
            continue
        origin = q["origin"]
        lines = [GENERATED, "", "# " + md(q["id"]), "", "**Status:** " + md(q["status"]) + " · **Kind:** " + md(q["kind"]), "", md(q["statement"]), ""]
        if origin["type"] == "literature":
            lines += [f"Source: {md(origin['authors'])} ({md(origin['year'])}). [{md(origin['title'])}](<{origin['url']}>). {md(origin['locator'])}.", ""]
        else:
            names = [people[p["contributor"]]["name"] if "contributor" in p else p["name"] for p in origin["authors"]]
            lines += ["Original question by " + ", ".join(map(md, names)) + " (" + md(origin["date"]) + ").", "", md(origin["context"]), ""]
        if q["status_note"]:
            lines += ["## Status and known work", "", md(q["status_note"]), ""]
        if q["answer_ids"]:
            lines += ["## Registered answers and contributions", ""]
            for key in q["answer_ids"]:
                a = indexed[key]
                target = posixpath.relpath(a["path"], f"questions/{q['id']}")
                cov = "complete" if q["id"] in a["settles"] else "partial" if q["id"] in a["advances"] else a["coverage"] if a["question_id"] == q["id"] else "related"
                lines.append(f"- [{md(a['title'])}](<{target}>) — {cov}; see the answer record for evidence and authorship.")
            lines.append("")
        if q["formalizations"]:
            lines += ["## Formal statements", "", "See question.json for the formalization locations and fidelity records.", ""]
        lines += ["[Canonical JSON record](question.json)", ""]
        content = "\n".join(lines)
        if not path.exists() or path.read_text(encoding="utf-8") != content:
            path.write_text(content, encoding="utf-8")
            count += 1
    return count


def tsv(text):
    reader = csv.reader(io.StringIO(text), delimiter="\t", quoting=csv.QUOTE_NONE)
    head = next(reader)
    result = []
    for i, row in enumerate(reader, 2):
        require(len(row) == len(head), f"legacy TSV row {i} has {len(row)} fields, expected {len(head)}")
        result.append(dict(zip(head, row)))
    return result


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True, encoding="utf-8")


def import_records(qrows, drows, prrows, audits, snapshot, existing_paths):
    require(re.fullmatch(r"[0-9a-f]{40}", snapshot), "source commit must be a full immutable SHA")
    questions = {q["id"]: q for q in qrows}
    require(len(questions) == len(qrows), "duplicate legacy question IDs")
    packages = {d["Directory"]: d for d in drows}
    require(len(packages) == len(drows), "duplicate legacy package paths")
    records = {}
    credit = [{"id": "vltanh", "roles": ["registry-curation"], "description": "Responsible contributor for the historical catalogue import; original authors credited separately."}]
    for qid, q in questions.items():
        works = list(dict.fromkeys(x for x in q["works"].split(" ; ") if x))
        records[f"questions/{qid}/question.json"] = {
            "schema_version": 1, "id": qid, "title": q["paper"] + " — question " + qid,
            "statement": q["question"], "kind": q["kind"], "topics": list(dict.fromkeys([q["hub"], q["family"]])),
            "origin": {"type": "literature", "title": q["paper"], "authors": q["authors"], "year": q["year"], "url": q["link"], "locator": q["where"], "part": q["part"]},
            "contributors": credit, "automation": [], "formalizations": [], "status": q["status"], "status_note": q["known"],
            "related_work": [{"citation": x, "relationship": "unknown"} for x in works],
            "legacy": {"source_commit": snapshot, "package_paths": q["drafts"], "works_raw": q["works"], "note": "Historical formalization and automation metadata not independently audited."}}
    skipped = []
    for p in prrows:
        path = p["Package path"]
        if path in packages:
            continue
        if path.startswith("drafts/") and path in existing_paths and p["Question"] in questions:
            packages[path] = {"Directory": path, "Draft": path.rsplit("/", 1)[-1], "Question": p["Question"], "Settles": "", "Advances": "", "Review": "", "Lean imports": "", "Representative Lean declarations": "", "Scope of verification": "Historical PR mapping; scope not classified in the legacy package index."}
        else:
            skipped.append(p)
    by_audit = {p: [] for p in packages}
    by_pr = {p: [] for p in packages}
    for a in audits:
        path = a["Lake project"]
        candidates = [p for p in packages if path == p or path.startswith(p + "/")]
        if candidates:
            by_audit[max(candidates, key=len)].append(a)
    for p in prrows:
        if p["Package path"] in by_pr:
            by_pr[p["Package path"]].append(p)
    missing_paths = []
    for path, d in packages.items():
        require(path.startswith("drafts/"), f"unexpected legacy package path {path}")
        if path not in existing_paths:
            missing_paths.append(path)
        home = "/".join(path.split("/")[:2])
        qid = d["Question"] or packages.get(home, {}).get("Question")
        require(qid in questions, f"no primary question for {path}")
        aid = "legacy-" + path.removeprefix("drafts/").replace("/", "--").lower()
        require(re.fullmatch(r"[a-z0-9][a-z0-9_.-]*", aid), f"invalid answer ID: {aid}")
        settles = list(dict.fromkeys(d["Settles"].split()))
        advances = list(dict.fromkeys(x for x in d["Advances"].split() if x not in settles))
        require(set(settles + advances) <= questions.keys(), f"unknown question references: {path}")
        coverage = "complete" if qid in settles else "partial" if qid in advances else "unclassified"
        pp = by_pr[path]
        links = list(dict.fromkeys(REPO + "/pull/" + p["PR"] for p in pp))
        q = questions[qid]
        locations = ([{"type": "repository", "url": REPO, "commit": snapshot, "path": path}] if path in existing_paths else
                     [{"type": "other", "url": u, "citation": "Historical pull request", "locator": "See original PR head and files."} for u in links])
        require(locations, f"unreachable legacy package: {path}")
        record = {"schema_version": 1, "id": aid, "question_id": qid, "title": d["Draft"], "kind": "other", "coverage": coverage, "lifecycle": "active",
                  "claimants": ["vltanh"], "authors": [], "contributors": [{"id": "vltanh", "roles": ["responsible-claimant"], "description": "Responsible legacy claimant per maintainer direction; consult original manuscript for author byline and actual roles."}],
                  "automation": [], "scope": d["Scope of verification"] or "See linked historical package for the exact scope.", "limitations": "Imported historical claim; original paper, author byline, automation and exact statement fidelity have not been independently audited by this import.",
                  "settles": settles, "advances": advances, "locations": locations, "review": {"state": "unknown", "reviewers": [], "notes": "No human review inferred from legacy labels."},
                  "verification": {k: {"state": "unknown", "evidence": "Historical inventory and original package retained under legacy; no fresh check performed."} for k in CHECKS},
                  "license": "Apache-2.0", "provenance": {"references": [{"citation": q["paper"] + " (" + q["year"] + ")", "url": q["link"], "locator": q["where"]}], "pull_requests": links, "notes": "Historical source snapshot; original byline and automation are preserved in the linked material."},
                  "legacy": {"source_commit": snapshot, "original_row": d, "pr_associations": pp, "build_inventory": by_audit[path]}}
        target = f"questions/{qid}/answers/{aid}/answer.json"
        require(target not in records, f"duplicate migration destination {target}")
        records[target] = record
    return records, {"question_count": len(questions), "answer_count": len(packages), "unmapped_pr_rows": skipped, "missing_package_paths": missing_paths,
                     "unassigned_build_inventory": [a for a in audits if not any(a in v for v in by_audit.values())]}


def migrate(root, snapshot):
    require(re.fullmatch(r"[0-9a-f]{40}", snapshot), "source commit must be a full immutable SHA")
    def table(p):
        return tsv(git(root, "show", f"{snapshot}:{p}"))
    paths = set(git(root, "ls-tree", "-r", "-d", "--name-only", snapshot, "drafts/").splitlines())
    records, report = import_records(table("questions.tsv"), table("drafts.tsv"), table("research/pull-requests/question-paths.tsv"), table("research/pull-requests/lean-build-audit.tsv"), snapshot, paths)
    v = validators(root)
    for path, record in records.items():
        check_schema(v["question" if path.endswith("question.json") else "answer"], record, path)
        dest = root / path
        require(not dest.exists() or load(dest) == record, f"refusing to overwrite distinct existing record: {path}")
    for path, record in records.items():
        dest = root / path
        if not dest.exists():
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(dump(record), encoding="utf-8")
    print(dump(report))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=ROOT)
    sub = p.add_subparsers(dest="command", required=True)
    sub.add_parser("validate")
    sub.add_parser("render")
    i = sub.add_parser("index")
    i.add_argument("--output", type=Path, required=True)
    m = sub.add_parser("import-legacy")
    m.add_argument("--source-commit", required=True)
    args = p.parse_args()
    if args.command == "import-legacy":
        migrate(args.root, args.source_commit)
    people, questions, answers = read_registry(args.root)
    if args.command == "render":
        print(f"Rendered {render_pages(args.root, people, questions, answers)} question pages.")
    if args.command == "index":
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(dump(make_index(people, questions, answers)), encoding="utf-8")
    print(f"Validated {len(people)} contributors, {len(questions)} questions, {len(answers)} answers.")


if __name__ == "__main__":
    main()
