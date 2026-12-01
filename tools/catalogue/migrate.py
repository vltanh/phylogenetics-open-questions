#!/usr/bin/env python3
"""Replay the initial Catalogue v2 import from immutable Git snapshots."""
import argparse
from collections import Counter, defaultdict
import copy
import csv
import json
import re
import subprocess
from pathlib import Path

from model import ROOT

REPO = "https://github.com/vltanh/phylogenetics-open-questions"
PROPOSAL = "c0d48863456414f03ae3e837c29391ecea887e50"
BASE = "f1b72f26a0a0763302ac7caf90e0f060fc6fd719"
AUDIT = Path("research/pull-requests/lean-build-audit.tsv")
PR_INDEX = Path("research/pull-requests/pull-requests.tsv")
PR_MAP = Path("research/pull-requests/question-paths.tsv")
LABELS = ROOT / "docs/pr-label-audit.tsv"
PACKAGE_MAP = ROOT / "docs/package-map.tsv"
DECISIONS = ROOT / "tools/catalogue/classification/decisions.json"
REPORT = ROOT / "tools/catalogue/migration-report.json"
GROUPS = ("questions", "answers", "relationships", "formalizations")


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args], encoding="utf-8")


def pinned(path, commit=BASE, directory=False):
    route = "tree" if directory else "blob"
    return f"{REPO}/{route}/{commit}/{path}"


def tsv(lines):
    reader = csv.DictReader(lines, delimiter="\t", quoting=csv.QUOTE_NONE)
    rows = list(reader)
    if any(None in row or None in row.values() for row in rows):
        raise ValueError(f"Malformed TSV with columns {reader.fieldnames}")
    return rows


def snapshot(path):
    return tsv(git("show", f"{BASE}:{path}").split("\n"))


def proposal_shards(directory, prefix="catalogue-"):
    names = git("ls-tree", "--name-only", f"{PROPOSAL}:{directory}").splitlines()
    return [
        row
        for name in names if name.startswith(prefix)
        for row in json.loads(git("show", f"{PROPOSAL}:{directory}/{name}"))
    ]


def results(pr_json):
    if pr_json is None:
        return {row["pr"]: row for row in tsv(LABELS.read_text().split("\n"))}
    return {
        str(row["number"]): {
            "pr": str(row["number"]), "state": row["state"].lower(),
            "live_head": row["headRefOid"], "labels": ", ".join(sorted(label["name"] for label in row["labels"])),
            "title": " ".join(row["title"].split()), "url": row["url"],
            "base_branch": row["baseRefName"], "author": (row["author"] or {}).get("login", ""),
        }
        for row in json.loads(pr_json.read_text())
    }


def question_record(row, existing):
    return {
        **existing,
        "id": row["id"],
        "title": row["paper"],
        "statement": row["question"],
        "source": {
            "title": row["paper"], "authors": row["authors"], "year": row["year"],
            "url": row["link"], "location": row["where"], "part": row["part"],
        },
        "topics": list(dict.fromkeys([row["hub"], row["family"]])),
        "kind": row["kind"],
        "contributors": existing.get("contributors", ["vltanh"]),
        "related_questions": existing.get("related_questions", []),
        "status": row["status"],
        "status_basis": {"type": "legacy_import", "note": "Catalogue status at the pinned migration source."},
        "legacy": {"source_commit": BASE, "known": row["known"], "drafts": row["drafts"], "works": row["works"]},
    }


def package_row(answer):
    meta = answer["legacy"]
    return {
        "Directory": meta["path"], "Draft": answer["title"], "Question": meta["primary_question"],
        "Settles": " ".join(meta["settles"]), "Advances": " ".join(meta["advances"]), "Review": meta["review"],
        "Lean imports": meta["imports"], "Representative Lean declarations": meta["representative_declarations"],
        "Scope of verification": meta["scope"],
    }


def package_record(row, old, classified, maps, questions, pulls, index, decisions):
    path = row["Directory"]
    primary = row["Question"]
    settles = set(row["Settles"].split())
    advances = set(row["Advances"].split())
    prs = sorted({item["PR"] for item in maps}, key=int)
    relations = {rel["qid"]: rel for rel in classified.get("relations", [])}
    origin = classified.get("origin", "unclassified")
    matched = {n for n in prs if pulls[n]["live_head"] == index[n]["Head"]}
    direct_labels = set()
    if len(prs) == 1 and prs[0] in matched and int(prs[0]) > 52:
        direct_labels = set(pulls[prs[0]]["labels"].split(", "))
        if origin == "unclassified" and ("Claimed" in direct_labels or "Partial" in direct_labels):
            origin = "original"
        elif origin == "unclassified" and direct_labels == {"Literature"}:
            origin = "literature_derived"

    linked = {primary, *settles, *advances, *relations, *(item["Question"] for item in maps)}
    final = []
    for qid in sorted(linked & questions.keys()):
        rel = relations.get(qid, {})
        explicit = [decisions[n][qid] for n in prs if qid in decisions.get(n, {})]
        if len(explicit) > 1:
            raise ValueError(f"Conflicting decisions for {path} and {qid}")
        if explicit:
            origin, kind, reason = explicit[0]
        elif qid in advances and (qid not in settles or questions[qid]["status"] == "partial"):
            kind, reason = "partial_answer", "Current package Advances column."
        elif qid in settles and rel.get("type") in {"extension", "alternative_proof", "correction"}:
            kind, reason = rel["type"], rel["reason"]
        elif qid in settles:
            kind, reason = "resolution", "Current package Settles column."
        elif rel.get("type") not in (None, "unclassified") and classified.get("basis"):
            kind, reason = rel["type"], rel["reason"]
        elif qid == primary and direct_labels == {"Partial", "Literature"}:
            kind, reason = "partial_answer", "Matching source PR declares partial scope and credits prior work."
        elif qid == primary and direct_labels == {"Partial"}:
            kind, reason = "partial_answer", "Matching source PR declares partial scope."
        elif qid == primary and direct_labels == {"Claimed"}:
            kind, reason = "resolution", "Matching source PR claims a complete answer; pending fidelity assessment."
        else:
            kind, reason = "unclassified", "Package association with no reconciled scope at this revision."
        final.append({"qid": qid, "type": kind, "reason": reason,
                      "legacy_settles": qid in settles, "legacy_advances": qid in advances})

    legacy = {
        "source_commit": BASE, "path": path, "primary_question": primary, "settles": row["Settles"],
        "advances": row["Advances"], "review": row["Review"], "imports": row["Lean imports"],
        "representative_declarations": row["Representative Lean declarations"], "scope": row["Scope of verification"],
        "prs": prs, "package_path": "answers/packages/" + path.removeprefix("drafts/"),
        "classification": {
            "basis": "current_migration", "relations": final,
            "proposal_basis": classified.get("basis"),
            "canonical_pr": classified.get("canonical_pr"),
            "proposal_duplicate_label": classified.get("duplicate_label"),
        },
    }
    if old:
        legacy["proposal_record"] = old["id"]
    prior = [a for a in old.get("references", []) if a not in {pulls[n]["url"] for n in prs}]
    return {
        "id": old.get("id", "answer--" + path.removeprefix("drafts/").replace("/", "--")),
        "title": row["Draft"], "statement": row["Scope of verification"] or "See the package for its research statements.",
        "proof": [pinned(path, directory=True)], "origin": origin, "authors": [],
        "contributors": ["vltanh"],
        "attribution_note": "Historical submission curated and attributed to responsible claimant vltanh. Mathematical bylines and AI disclosures are recorded in the pinned artifact where available.",
        "status": classified.get("status", "claimed"),
        "dependencies": old.get("dependencies", []),
        "references": [pulls[n]["url"] for n in prs] + prior,
        "legacy": legacy,
    }


def literature_record(qid, q, old):
    meta = q["legacy"]
    refs = list(dict.fromkeys(x for x in meta["works"].split(" ; ") if x))
    status = q["status"]
    kind = {"solved": "resolution", "partial": "partial_answer"}.get(status, "unclassified")
    reason = "Cited works and status in the historical question catalogue."
    return {
        "id": old.get("id", f"literature--{qid}"),
        "title": f"Literature evidence for {qid}", "statement": meta["known"] or f"Bibliography for {qid}.",
        "proof": [*refs, pinned("questions.tsv")], "origin": "literature", "authors": [],
        "contributors": ["vltanh"],
        "attribution_note": "Mathematical credit belongs to the cited authors. The historical catalogue summary may describe both published and project work.",
        "status": "established" if status == "solved" else "claimed", "dependencies": [],
        "references": refs,
        "legacy": {
            "source_commit": BASE, "question_id": qid, "status": status, "works": meta["works"],
            "classification": {"basis": "main_question_catalogue",
                               "relations": [{"qid": qid, "type": kind, "reason": reason}]},
        },
    }


def literature_records(questions, baseline, decisions, pulls):
    records = {}
    for qid, q in questions.items():
        aid = f"literature--{qid}"
        old = baseline.get(aid, {})
        if q["legacy"]["works"]:
            records[aid] = literature_record(qid, q, old)
        elif old:
            records[aid] = copy.deepcopy(old)
    records.update({aid: copy.deepcopy(old) for aid, old in baseline.items() if aid.startswith("legacy-answer--")})
    for n, cases in decisions["literature"].items():
        for qid, (kind, statement, *refs) in cases.items():
            current = records.get(f"literature--{qid}")
            if current and current["status"] == "established":
                continue
            aid = f"literature--{qid}--pr-{n}" if current else f"literature--{qid}"
            records[aid] = {
                "id": aid, "title": f"Literature evidence for {qid}",
                "statement": statement, "proof": refs or [pulls[n]["url"]],
                "origin": "literature", "authors": [], "contributors": ["vltanh"],
                "attribution_note": "The cited authors have mathematical credit; vltanh curated the historical submission.",
                "status": "claimed", "dependencies": [], "references": [*refs, pulls[n]["url"]],
                "legacy": {
                    "source_commit": BASE, "question_id": qid, "prs": [n],
                    "classification": {"basis": "scoped_literature_candidate",
                                       "relations": [{"qid": qid, "type": kind, "reason": statement}]},
                },
            }
    for qid, note in decisions["candidate_corrections"].items():
        aid = f"literature--{qid}"
        if aid in records and records[aid]["legacy"]["classification"]["basis"] == "explicit_pr_literature_candidate":
            legacy = records[aid]["legacy"]
            legacy["classification"]["basis"] = "proposal_candidate_outside_scope"
            legacy["classification"]["relations"] = [{"qid": qid, "type": "unclassified", "reason": note}]
            records[aid]["origin"] = "unclassified"
            records[aid]["title"] = f"Historical literature candidate for {qid}"
            records[aid]["statement"] = note
    return records


def build_result(row):
    followup = row["Follow-up"]
    first = row["Initial build"]
    if followup.startswith("Passed and axiom-audited"):
        return "passed_and_axiom_audited"
    if (followup or first) == "Passed":
        return "passed_build_only"
    if (followup or first) == "Timed out":
        return "timed_out"
    if (followup or first) == "Compilation failed":
        return "failed"
    return "not_run"


def formalization_records(packages, baseline, projects):
    out = {}
    by_path = {row["legacy"]["path"]: row for row in packages.values()}
    for row in projects:
        path = row["Lake project"]
        parent = Path(path)
        while parent != Path(".") and parent.as_posix() not in by_path:
            parent = parent.parent
        answer = by_path[parent.as_posix()]
        old = baseline.get(path, {})
        aid = answer["id"]
        fid = old.get("id", "lean--" + aid.removeprefix("answer--") + "--" + path.removeprefix(parent.as_posix()).strip("/").replace("/", "--"))
        legacy = answer["legacy"]
        out[fid] = {
            "id": fid, "target_type": "answer", "target_id": aid, "contributors": ["vltanh"],
            "attribution_note": "Source credit and historical mechanical evidence come from the pinned package and Lean audit.",
            "language": "Lean", "source": pinned(path, directory=True), "declarations": old.get("declarations", []),
            "toolchain": row["Lean toolchain"] or None, "dependencies": old.get("dependencies", []),
            "legacy": {
                "source_commit": BASE, "project": path,
                "package_path": "answers/packages/" + path.removeprefix("drafts/"),
                "initial_build": row["Initial build"], "followup": row["Follow-up"],
                "diagnostic": row["First compiler diagnostic"], "recorded_build_result": build_result(row),
                "review": legacy["review"], "representative_declarations": legacy["representative_declarations"],
            },
        }
    return out


def relationship_records(answers, questions):
    out = {}
    for aid, a in answers.items():
        classification = a["legacy"]["classification"]
        for rel in classification["relations"]:
            qid = rel["qid"]
            rid = f"{aid}--{qid}"
            out[rid] = {
                "id": rid, "question_id": qid, "answer_id": aid, "type": rel["type"], "scope": rel["reason"],
                "legacy": {"source_commit": a["legacy"]["source_commit"], "classification_basis": classification["basis"],
                           "legacy_settles": rel.get("legacy_settles", False), "legacy_advances": rel.get("legacy_advances", False),
                           "legacy_question_status": questions[qid]["status"]},
            }
    return out


def audit_labels(pulls, index, maps, packages, decisions, baseline):
    prior = {str(row["pr"]): ", ".join(sorted(row["labels"]))
             for r in baseline.values() for row in r.get("evidence", [])}
    fields = ["pr", "state", "live_head", "labels", "title", "url", "base_branch", "author",
              "indexed_head", "indexed_state", "proposal_labels", "mapped_questions", "scope",
              "assessment", "note", "proposed_labels", "proposed_labels_reason"]
    lines = ["\t".join(fields)]
    for n, pr in sorted(pulls.items(), key=lambda pair: int(pair[0])):
        archived = index.get(n, {})
        mappings = maps.get(n, [])
        question_ids = sorted({m["Question"] for m in mappings if m["Question"]})
        scope = set()
        for m in mappings:
            package = packages.get(m["Package path"])
            if package:
                scope.update(f'{rel["qid"]}={rel["type"]}' for rel in package["legacy"]["classification"]["relations"])
        labels = set(pr["labels"].split(", ")) - {""}
        relation_types = {s.split("=", 1)[1] for s in scope}
        if n in decisions["pr_labels"]:
            assessment, note = decisions["pr_labels"][n]
        elif not labels and n in {"524", "525", "575", "584", "585"}:
            assessment, note = "administrative", "Administrative proposal or duplicate consolidation."
        elif not archived:
            assessment, note = "outside_snapshot", "Live PR beyond the pinned package index. Mathematical scope not imported."
        elif archived["Head"] != pr["live_head"]:
            assessment, note = "revision_changed", "Live labels apply to a different revision; inspect it before applying labels to the imported package."
        elif not scope or relation_types == {"unclassified"}:
            assessment, note = "review", "No classified package scope at the pinned revision."
        elif "Claimed" in labels and relation_types <= {"partial_answer", "unclassified"}:
            assessment, note = "review", "Claimed label with partial question scope. Check whether the PR contains a narrower complete theorem."
        elif "Partial" in labels and "resolution" in relation_types:
            assessment, note = "mixed_scope", "PR has Partial plus at least one complete package association. Review scope at question level."
        elif "Literature" in labels:
            assessment, note = "literature_recorded", "Live literature label recorded. Consult the individual package and cited result for exact resolution scope."
        else:
            assessment, note = "recorded", "Live label checked against the indexed head and package scope."
        proposal = decisions["proposed_labels"].get(n, {})
        row = {**pr, "indexed_head": archived.get("Head", ""), "indexed_state": archived.get("GitHub status", ""),
               "proposal_labels": prior.get(n, ""), "mapped_questions": " ".join(question_ids),
               "scope": " ".join(sorted(scope)), "assessment": assessment, "note": note,
               "proposed_labels": ", ".join(proposal.get("labels", [])),
               "proposed_labels_reason": proposal.get("reason", "-")}
        lines.append("\t".join(row[field] for field in fields))
    return "\n".join(lines) + "\n"


def shards(directory, rows):
    dest = ROOT / directory
    previous = set(dest.glob("catalogue-*.json"))
    values = sorted(rows.values(), key=lambda row: row["id"])
    for start in range(0, len(values), 500):
        path = dest / f"catalogue-{start // 500:03d}.json"
        encoded = ",\n".join(json.dumps(r, ensure_ascii=False, separators=(",", ":")) for r in values[start:start + 500])
        yield path, f"[\n{encoded}\n]\n"
        previous.discard(path)
    if previous:
        raise ValueError(f"Remove obsolete generated shards explicitly: {sorted(previous)}")


def package_locations(packages, by_path, recovered, roots):
    lines = ["legacy_path\tpackage_path\tanswer_id\tquestion_ids\tprs\tnote"]
    for path in sorted({*packages, *recovered, *roots}):
        record = packages.get(path, {})
        maps = by_path.get(path, [])
        relations = record.get("legacy", {}).get("classification", {}).get("relations", [])
        qids = {rel["qid"] for rel in relations} | {r["Question"] for r in maps if r["Question"]}
        prs = {r["PR"] for r in maps}
        note = recovered.get(path, {}).get("note", "")
        if not record and not note:
            raise ValueError(f"No registry record or migration decision for {path}")
        lines.append("\t".join((path, "answers/packages/" + path.removeprefix("drafts/"),
                                record.get("id", ""), " ".join(sorted(qids)),
                                " ".join(sorted(prs, key=int)), note or "Registered answer.")))
    return "\n".join(lines) + "\n"


def generate(pulls):
    decisions = json.loads(DECISIONS.read_text())
    source_questions = snapshot("questions.tsv")
    indexed = {r["PR"]: r for r in snapshot(PR_INDEX)}
    if not indexed.keys() <= pulls.keys():
        raise ValueError("PR metadata lacks indexed pull requests.")
    path_map = snapshot(PR_MAP)
    by_pr = defaultdict(list)
    by_path = defaultdict(list)
    for row in path_map:
        by_pr[row["PR"]].append(row)
        by_path[row["Package path"]].append(row)
    for n, cases in decisions["package_relationships"].items():
        if n not in indexed or any(qid not in {r["Question"] for r in by_pr[n]} for qid in cases):
            raise ValueError(f"Scope correction lacks matching PR and question: {n}")
    baseline = {g: {r["id"]: r for r in proposal_shards(g)} for g in GROUPS}
    classes = {r["path"]: r for r in proposal_shards("tools/catalogue/classification", "packages-")}
    questions = {q["id"]: question_record(q, baseline["questions"].get(q["id"], {})) for q in source_questions}
    if not baseline["questions"].keys() <= questions.keys():
        raise ValueError("Source removed questions imported by #585.")
    rows = {r["Directory"]: r for r in snapshot("drafts.tsv")}
    legacy_packages = {r["legacy"]["path"]: r for r in baseline["answers"].values() if "path" in r["legacy"]}
    for r in legacy_packages.values():
        rows.setdefault(r["legacy"]["path"], package_row(r))
    recovered = decisions["recovered_packages"]
    roots = ["drafts/" + path for path in git("ls-tree", "--name-only", f"{BASE}:drafts").splitlines()]
    for path, info in recovered.items():
        if "kind" in info:
            primary = by_path[path][0]["Question"]
            rows[path] = {
                "Directory": path, "Draft": info["title"], "Question": primary,
                "Settles": "", "Advances": "", "Review": "", "Lean imports": "",
                "Representative Lean declarations": "", "Scope of verification": info["note"],
            }
            classes[path] = {"origin": "original", "basis": "recovered_variant",
                             "relations": [{"qid": primary, "type": info["kind"], "reason": info["note"]}]}
    by_package_path = {
        path: package_record(row, legacy_packages.get(path, {}), classes.get(path, {}),
                             by_path[path], questions, pulls, indexed, decisions["package_relationships"])
        for path, row in sorted(rows.items())
    }
    packages = {r["id"]: r for r in by_package_path.values()}
    if len(packages) != len(rows):
        raise ValueError("Package answer ID collision.")
    answers = {**literature_records(questions, baseline["answers"], decisions, pulls), **packages}
    missing = baseline["answers"].keys() - answers.keys()
    if missing:
        raise ValueError(f"Missing #585 answer IDs: {sorted(missing)}")
    projects = snapshot(AUDIT)
    formalizations = formalization_records(packages, {r["legacy"]["project"]: r for r in baseline["formalizations"].values()}, projects)
    catalogue = {"questions": questions, "answers": answers,
                 "relationships": relationship_records(answers, questions), "formalizations": formalizations}
    for field, records in catalogue.items():
        if not baseline[field].keys() <= records.keys():
            raise ValueError(f"Lost #585 {field} IDs: {sorted(baseline[field].keys() - records.keys())}")
        yield from shards(field, records)
    yield PACKAGE_MAP, package_locations(by_package_path, by_path, recovered, roots)
    yield LABELS, audit_labels(pulls, indexed, by_pr, by_package_path, decisions, classes)
    report = {
        "source_commit": BASE, "proposal_commit": PROPOSAL,
        "counts": {k: len(v) for k, v in catalogue.items()},
        "packages": len(packages), "package_trees": len(roots),
        "research_checkpoints": sum("kind" not in info for info in recovered.values()),
        "indexed_pull_requests": len(indexed), "github_pull_requests_checked": len(pulls),
        "live_head_differs_from_index": [int(n) for n in indexed if indexed[n]["Head"] != pulls[n]["live_head"]],
        "question_status": Counter(q["status"] for q in questions.values()),
        "answer_origin": Counter(a["origin"] for a in answers.values()),
        "relationship_types": Counter(r["type"] for r in catalogue["relationships"].values()),
        "historical_lean_build_result": Counter(f["legacy"]["recorded_build_result"] for f in formalizations.values()),
    }
    yield REPORT, json.dumps(report, indent=2, sort_keys=True) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pulls", type=Path, help="JSON list from gh pr list. Defaults to the frozen PR audit metadata.")
    parser.add_argument("--check", action="store_true", help="Compare generated files without writing")
    args = parser.parse_args()
    stale = []
    generated = list(generate(results(args.pulls)))
    for path, content in generated:
        if args.check:
            if not path.is_file() or path.read_text() != content:
                stale.append(path.relative_to(ROOT))
        else:
            path.write_text(content, encoding="utf-8")
    if stale:
        raise SystemExit(f"Migration replay differs: {', '.join(map(str, stale))}")


if __name__ == "__main__":
    main()
