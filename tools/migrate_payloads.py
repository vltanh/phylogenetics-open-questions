#!/usr/bin/env python3
"""One-time, non-history-rewriting relocation of the imported legacy payloads.

Requires a clean migration branch, the validated JSON import, and the exact
legacy source commit. Move each root package intact; check every tree hash
before committing; leave all previous material reachable at the source commit.
"""
import argparse
import json
import posixpath
import shutil
from pathlib import Path

import registry

ROOT = Path(__file__).resolve().parents[1]


def trees(root, rev, *extra):
    data = registry.git(root, "ls-tree", "-z", "-d", *extra, rev)
    out = {}
    for entry in data.split("\0"):
        if entry:
            header, path = entry.split("\t", 1)
            mode, kind, sha = header.split()
            registry.require(kind == "tree", f"unexpected {kind} at {path}")
            out[path] = sha
    return out


def run(root, source):
    registry.require(not registry.git(root, "status", "--porcelain").strip(), "migration requires clean checkout")
    for path in ("drafts", "research", "questions.tsv", "drafts.tsv", "questions/directories.tsv",
                 "tools/scripts", "tools/checks", ".github/scripts", "docs/LICENSE"):
        registry.require(not registry.git(root, "diff", "--name-only", source, "--", path).strip(),
                         f"legacy source differs from pinned revision at {path}")
    people, questions, answers = registry.read_registry(root)
    legacy = {}
    for (qid, aid), a in answers.items():
        if a.get("legacy", {}).get("source_commit") != source:
            continue
        path = a["legacy"]["original_row"]["Directory"]
        registry.require(path not in legacy, f"duplicate source path: {path}")
        legacy[path] = (qid, aid, a)
    old = trees(root, f"{source}:drafts")
    roots = {f"drafts/{p}": sha for p, sha in old.items()}
    registry.require(roots and roots.keys() <= legacy.keys(), "every original root package must have an answer record")
    registry.require({p.name for p in (root / "drafts").iterdir()} == set(old), "unexpected unindexed legacy files")
    mapping = {}
    for old_path in sorted(roots):
        qid, aid, _ = legacy[old_path]
        new = f"questions/{qid}/answers/{aid}/payload"
        registry.require(not (root / new).exists(), f"destination exists: {new}")
        mapping[old_path] = new
    for path in legacy:
        home = "/".join(path.split("/")[:2])
        registry.require(home in mapping and (root / path).is_dir(), f"missing legacy package: {path}")
    # Move the entire tree, including variants, without modifying a single payload byte.
    for old_path, new in mapping.items():
        shutil.move(str(root / old_path), str(root / new))
    (root / "drafts").rmdir()
    for path, (qid, aid, a) in legacy.items():
        home = "/".join(path.split("/")[:2])
        new = mapping[home] + path[len(home):]
        registry.require((root / new).is_dir(), f"missing migrated package: {new}")
        record_dir = root / "questions" / qid / "answers" / aid
        location = {"type": "local", "path": "payload"} if home == path else {"type": "registry-path", "path": new}
        a["locations"] = [location, *a["locations"]]
        (record_dir / "answer.json").write_text(registry.dump(a), encoding="utf-8")
        rel = posixpath.relpath(new, f"questions/{qid}/answers/{aid}")
        old_url = f"{registry.REPO}/tree/{source}/{path}"
        readme = record_dir / "README.md"
        verify = record_dir / "VERIFICATION.md"
        registry.require(not readme.exists() and not verify.exists(), f"unexpected existing generated wrapper at {record_dir}")
        readme.write_text(
            f"# {registry.md(a['title'])}\n\n"
            f"**Question:** [{qid}](../../question.json) · **Answer:** {aid}\n\n"
            f"**Coverage:** {a['coverage']} · **Responsible legacy claimant:** The-Anh Vu-Le\n\n"
            f"{registry.md(a['scope'])}\n\n"
            f"[Preserved research payload](<{rel}/>) · [Original immutable location]({old_url}) · "
            "[Answer metadata](answer.json) · [Historical verification](VERIFICATION.md)\n\n"
            "This is an imported historical research contribution. Consult the preserved manuscript and original credits "
            "for actual authorship, AI assistance, theorem statements and proof details. The payload was moved without modifying its bytes; "
            "historical root-relative instructions may require the original pinned checkout.\n", encoding="utf-8")
        v = a["legacy"]["build_inventory"]
        lines = ["# Verification and provenance", "", "No new Lean, Comparator, paper or human-review check was performed by this migration.", "",
                 "The historical index records the following scope:", "", registry.md(a["scope"]), "",
                 f"[Original package at immutable commit]({old_url}) · [Structured record](answer.json)", "",
                 "The original build inventory and PR associations are preserved verbatim in answer.json. Historical recorded outcomes are not new verification.", ""]
        for item in v:
            lines += ["- " + "; ".join(f"{registry.md(k)}: {registry.md(val)}" for k, val in item.items() if val)]
        verify.write_text("\n".join(lines) + "\n", encoding="utf-8")

    # All old logs, PR snapshots, tables and batch-specific tools are still
    # reachable at the pinned ancestor; do not duplicate them in the new tree.
    obsolete = ["research", "questions.tsv", "drafts.tsv", "questions/directories.tsv",
                "tools/scripts", "tools/checks", ".github/scripts", "docs/LICENSE"]
    old_workflows = registry.git(root, "ls-tree", "--name-only", f"{source}:.github/workflows").splitlines()
    obsolete += [".github/workflows/" + p for p in old_workflows]
    for rel in obsolete:
        p = root / rel
        if p.is_dir():
            shutil.rmtree(p)
        elif p.is_file():
            p.unlink()
    if (root / "docs").is_dir() and not any((root / "docs").iterdir()):
        (root / "docs").rmdir()
    # Retain a single compact provenance record rather than an entire duplicate archive.
    history = {"schema_version": 1, "legacy_commit": source,
               "legacy_repository": registry.REPO, "question_count": len(questions), "answer_count": len(answers),
               "moved_root_packages": len(mapping), "old_to_new_payload": mapping,
               "historical_paths": ["questions.tsv", "drafts.tsv", "research/pull-requests/pull-requests.tsv",
                                    "research/pull-requests/question-paths.tsv", "research/pull-requests/lean-build-audit.tsv",
                                    "research/notes", "research/pull-requests", "tools", ".github/workflows"],
               "notes": "All historical paths are relative to the immutable legacy_commit. Existing Palomar registrations continue to use their original commits and paths. The relocation did not rerun mathematical verification."}
    (root / "history.json").write_text(registry.dump(history), encoding="utf-8")
    people, questions, answers = registry.read_registry(root)
    pages = registry.render_pages(root, people, questions, answers)
    # Stage the proposed migration and check every original Git subtree.
    registry.git(root, "add", "-A")
    # A clean checkout can contain tracked files matching .gitignore; a normal
    # add would omit them at their new paths. Force-stage the moved payloads,
    # then verify every tree hash before allowing the commit.
    registry.git(root, "add", "-f", "--", *mapping.values())
    staged = registry.git(root, "write-tree").strip()
    staged_trees = trees(root, staged, "-r")
    for old_path, new in mapping.items():
        if staged_trees.get(new) != roots[old_path]:
            def leaves(rev):
                return {x.split("\t", 1)[1]: x.split("\t", 1)[0] for x in registry.git(root, "ls-tree", "-r", "-z", rev).split("\0") if x}
            before = leaves(f"{source}:{old_path}")
            after = leaves(f"{staged}:{new}")
            diff = [k for k in sorted(before.keys() | after.keys()) if before.get(k) != after.get(k)]
            raise ValueError(f"payload tree hash mismatch: {old_path} -> {new}: {[(k, before.get(k), after.get(k)) for k in diff[:12]]}")
    print(json.dumps({"verified_payload_trees": len(mapping), "question_records": len(questions),
                      "answer_records": len(answers), "rendered_pages": pages, "staged_tree": staged}, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source-commit", required=True)
    p.add_argument("--root", type=Path, default=ROOT)
    args = p.parse_args()
    run(args.root, args.source_commit)
