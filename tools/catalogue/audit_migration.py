#!/usr/bin/env python3
"""Audit the initial migration package tree, literal tables and replay."""
from collections import Counter
import subprocess

from migrate import AUDIT, BASE, PR_INDEX, PR_MAP, generate, git, results, snapshot
from model import ROOT, load


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    d = load()
    for path, expected in generate(results(None)):
        require(path.is_file() and path.read_text(encoding="utf-8") == expected,
                f"Migration replay differs at {path.relative_to(ROOT)}")

    old_tree = git("rev-parse", f"{BASE}:drafts").strip()
    new_tree = git("write-tree", "--prefix=answers/packages/").strip()
    require(old_tree == new_tree, "Tracked answer package tree differs from pinned drafts")
    subprocess.run(["git", "diff", "--exit-code", "--quiet", "--", "answers/packages"], cwd=ROOT, check=True)

    questions = d["questions"]
    packages = {a["legacy"]["path"]: a for a in d["answers"].values() if "path" in a.get("legacy", {})}
    projects = {f["legacy"]["project"]: f for f in d["formalizations"].values()}
    for row in snapshot("questions.tsv"):
        q = questions[row["id"]]
        require(q["statement"] == row["question"] and q["status"] == row["status"], f"Question mismatch: {q['id']}")
        require(all(q["legacy"][k] == row[k] for k in ("known", "drafts", "works")), f"Question provenance: {q['id']}")
    for row in snapshot("drafts.tsv"):
        a = packages[row["Directory"]]
        require(a["legacy"]["primary_question"] == row["Question"], f"Primary question changed: {a['id']}")
        for old, new in (("Settles", "settles"), ("Advances", "advances"), ("Review", "review"), ("Scope of verification", "scope")):
            require(a["legacy"][new] == row[old], f"Package lost {old}: {a['id']}")
    for row in snapshot(AUDIT):
        f = projects[row["Lake project"]]
        for old, new in (("Initial build", "initial_build"), ("Follow-up", "followup"), ("First compiler diagnostic", "diagnostic")):
            require(f["legacy"][new] == row[old], f"Formalization lost {old}: {f['id']}")
    require(len(projects) == len(snapshot(AUDIT)), "Missing or repeated Lake project")
    require(set(results(None)) >= {row["PR"] for row in snapshot(PR_INDEX)}, "Missing PR metadata")
    for row in snapshot(PR_MAP):
        if row["Package path"] in packages and row["Question"]:
            a = packages[row["Package path"]]
            require(row["PR"] in a["legacy"]["prs"], f"Missing package PR provenance: {a['id']}")
            require(any(rel["qid"] == row["Question"] for rel in a["legacy"]["classification"]["relations"]),
                    f"Missing package question association: {a['id']} / {row['Question']}")
    require(not d["reviews"] and not d["verifications"], "The initial import has no new assessments")
    print(f"Migration checked {len(questions)} questions, {len(packages)} package records, "
          f"{len(projects)} Lean projects, and {len(results(None))} PRs")
    print("Historical Lean results:", dict(Counter(f["legacy"]["recorded_build_result"] for f in projects.values())))
    print(f"Identical package Git tree: {new_tree}")


if __name__ == "__main__":
    main()
