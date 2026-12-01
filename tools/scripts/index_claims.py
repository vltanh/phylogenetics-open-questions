#!/usr/bin/env python3
"""Validate contributor-attributed claims and regenerate answers.tsv after migration.

Structural checks only: this does not verify mathematical correctness, authorship
consent, copyright ownership, or the substance of recorded verification evidence.
"""
import argparse
import csv
import io
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
SLUG = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
QID = re.compile(r"[a-z0-9][a-z0-9_.-]*")
KINDS = {"proof", "counterexample", "algorithm", "characterization", "literature", "formalization", "audit", "other"}
COVERAGE = {"complete", "partial", "not-an-answer"}
LIFECYCLE = {"active", "superseded", "withdrawn"}
REVIEW = {"not-reviewed", "reviewed", "concerns-raised"}
CHECKS = ("lean_build", "axiom_audit", "comparator", "independent_checks", "statement_fidelity")
STATES = {"not-run", "passed", "failed", "timeout", "not-applicable", "unknown"}
COLUMNS = ("Claim", "Question", "Directory", "Title", "Kind", "Coverage", "Lifecycle", "Claimants", "Authors", "Settles", "Advances", "Human review", *CHECKS)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rows(path):
    with path.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def identifiers(value, allowed, field, nonempty=False):
    require(isinstance(value, list) and all(isinstance(x, str) for x in value), f"{field}: expected ID list")
    require(not nonempty or value, f"{field}: at least one ID required")
    require(len(value) == len(set(value)), f"{field}: duplicate IDs")
    require(set(value) <= allowed, f"{field}: unknown IDs {sorted(set(value) - allowed)}")
    return set(value)


def nonblank(value):
    return isinstance(value, str) and bool(value.strip())


def load_claim(path, root, people, questions):
    m = json.loads(path.read_text(encoding="utf-8"))
    require(isinstance(m, dict), "expected a JSON object")
    q, slug = path.parent.parent.name, path.parent.name
    require(QID.fullmatch(q) and q in questions and SLUG.fullmatch(slug), "invalid question or claim directory ID")
    require(m["schema_version"] == 1 and m["question_id"] == q and m["claim_id"] == slug, "manifest IDs/schema do not match directory")
    for key in ("title", "scope", "limitations"):
        require(nonblank(m[key]), f"{key}: required; explicitly state none if appropriate")
    require(m["kind"] in KINDS and m["coverage"] in COVERAGE and m["lifecycle"] in LIFECYCLE, "invalid kind, coverage or lifecycle")
    claimants = identifiers(m["claimants"], people, "claimants", True)
    authors = identifiers(m["authors"], people, "authors")
    credits = m["credits"]
    require(isinstance(credits, list) and all(isinstance(c, dict) for c in credits), "credits: expected list of objects")
    credited = identifiers([c["contributor_id"] for c in credits], people, "credits", True)
    require(claimants | authors <= credited, "claimants and authors must have explicit credit records")
    for c in credits:
        require(isinstance(c["roles"], list) and c["roles"] and all(nonblank(x) for x in c["roles"]) and nonblank(c["description"]), "credits: specify roles and description")
    require(isinstance(m["automation"], list) and all(isinstance(a, dict) and nonblank(a.get("tool")) and nonblank(a.get("roles")) for a in m["automation"]), "automation: expected actual tool and roles for every entry")
    settles = identifiers(m["settles"], questions, "settles")
    advances = identifiers(m["advances"], questions, "advances")
    require(not settles & advances, "settles and advances must be disjoint")
    coverage = m["coverage"]
    require((q in settles) == (coverage == "complete"), "complete coverage must settle the primary question, and only complete coverage can settle it")
    require((q in advances) == (coverage == "partial"), "partial coverage must advance the primary question, and only partial coverage can advance it")
    if m["kind"] == "formalization":
        require(coverage == "not-an-answer" and not settles and not advances, "statement-only formalization cannot resolve or advance a question as a mathematical answer")
    review = m["review"]
    require(review["status"] in REVIEW and nonblank(review["notes"]), "invalid human review status or notes")
    reviewers = identifiers(review["reviewers"], people, "reviewers")
    require(review["status"] != "reviewed" or reviewers, "reviewed claims require named human reviewers")
    require(review["status"] != "not-reviewed" or not reviewers, "not-reviewed claims cannot list human reviewers")
    checks = m["verification"]
    require(set(checks) == set(CHECKS), "verification must record every specified check")
    for key in CHECKS:
        c = checks[key]
        require(c["state"] in STATES and isinstance(c["evidence"], str), f"{key}: invalid state or evidence")
        require(c["state"] not in {"passed", "failed", "timeout"} or nonblank(c["evidence"]), f"{key}: outcome needs evidence reference")
    p = m["provenance"]
    require(nonblank(p["license"]), "provenance: identify applicable license")
    require(isinstance(p["sources"], list) and p["sources"] and all(isinstance(s, dict) and nonblank(s.get("citation")) and nonblank(s.get("location")) for s in p["sources"]), "provenance: source citations and locations required")
    for key in ("related_claims", "pull_requests", "revisions"):
        require(isinstance(p[key], list), f"provenance.{key}: expected list")
    require(isinstance(m.get("palomar", []), list), "palomar: expected external record list")
    for key in ("README.md", "VERIFICATION.md"):
        require((path.parent / key).is_file(), f"missing {key}")
    return (f"{q}/{slug}", q, path.parent.relative_to(root).as_posix(), m["title"], m["kind"], coverage, m["lifecycle"], " ".join(m["claimants"]), " ".join(m["authors"]), " ".join(m["settles"]), " ".join(m["advances"]), review["status"], *(checks[k]["state"] for k in CHECKS))


def render(root):
    require((root / "answers").is_dir(), "answers/ does not exist: migration is not active; refusing to generate an empty index")
    persons = rows(root / "contributors.tsv")
    people = {r["id"] for r in persons}
    require(len(people) == len(persons) and all(SLUG.fullmatch(x) for x in people), "duplicate or invalid contributor IDs")
    require(all(nonblank(r["name"]) and nonblank(r["project_role"]) for r in persons), "contributor name and project role required")
    question_rows = rows(root / "questions.tsv")
    questions = {r["id"] for r in question_rows}
    require(len(questions) == len(question_rows), "duplicate question IDs")
    manifests = []
    for qdir in sorted((root / "answers").iterdir()):
        if not qdir.is_dir():
            continue
        require(qdir.name in questions, f"unknown question directory: {qdir.name}")
        for cdir in sorted(qdir.iterdir()):
            if cdir.is_dir():
                path = cdir / "claim.json"
                require(path.is_file(), f"missing manifest: {path.relative_to(root)}")
                manifests.append(path)
    require(manifests, "no claim manifests; refusing to generate an empty index")
    result = []
    for path in manifests:
        try:
            result.append(load_claim(path, root, people, questions))
        except (ValueError, KeyError, TypeError) as exc:
            raise ValueError(f"{path.relative_to(root)}: {exc}") from exc
    out = io.StringIO(newline="")
    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
    writer.writerow(COLUMNS)
    writer.writerows(result)
    return out.getvalue(), len(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--check", action="store_true", help="fail if answers.tsv is missing or stale")
    args = parser.parse_args()
    try:
        content, count = render(args.root)
        path = args.root / "answers.tsv"
        if args.check:
            require(path.is_file() and path.read_text(encoding="utf-8") == content, "answers.tsv is missing or stale")
        else:
            path.write_text(content, encoding="utf-8")
        print(f"{count} claim(s) validated; answers.tsv {'matches' if args.check else 'generated'}.")
    except (ValueError, KeyError, OSError, TypeError) as exc:
        print(exc, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
