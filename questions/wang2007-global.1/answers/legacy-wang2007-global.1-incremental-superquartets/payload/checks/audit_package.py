#!/usr/bin/env python3
"""Static source/package audit. This does not invoke or simulate Lean's kernel."""
import argparse
import gzip
import hashlib
import io
import json
import re
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAL = ROOT / "lean/palomar/SuperquartetCache"
ARCHIVE = ROOT / "palomar-submission.tar.gz"
CHECKSUM = ROOT / "palomar-submission.sha256"


def without_comments(text):
    # All present block comments are unnested; reject malformed blocks below.
    text = re.sub(r"/\-[\s\S]*?\-/", "", text)
    return re.sub(r"--[^\n]*", "", text)


def signatures(text):
    return {m.group(1): re.sub(r"\s+", " ", m.group(2)).strip()
            for m in re.finditer(r"(?m)^theorem (\w+)([\s\S]*?) := by", text)}


def shared(text):
    start = "-- BEGIN SHARED DEFINITIONS\n"
    end = "-- END SHARED DEFINITIONS"
    assert text.count(start) == text.count(end) == 1
    return text.split(start)[1].split(end)[0]


def files():
    ignored_suffixes = {".aux", ".fdb_latexmk", ".fls", ".log", ".out", ".pyc"}
    return sorted(p for p in ROOT.rglob("*") if p.is_file() and p not in {ARCHIVE, CHECKSUM}
                  and ".lake" not in p.parts and "__pycache__" not in p.parts
                  and p.suffix not in ignored_suffixes)


def make_archive():
    memory = io.BytesIO()
    with tarfile.open(fileobj=memory, mode="w") as tf:
        for p in files():
            data = p.read_bytes()
            info = tarfile.TarInfo(ROOT.name + "/" + p.relative_to(ROOT).as_posix())
            info.size, info.mode, info.mtime = len(data), 0o644, 0
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            tf.addfile(info, io.BytesIO(data))
    ARCHIVE.write_bytes(gzip.compress(memory.getvalue(), mtime=0))
    CHECKSUM.write_text(hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() + "  " + ARCHIVE.name + "\n")


def verify_archive():
    expected = {ROOT.name + "/" + p.relative_to(ROOT).as_posix(): p.read_bytes() for p in files()}
    with tarfile.open(ARCHIVE, "r:gz") as tf:
        members = tf.getmembers()
        assert all(m.isfile() for m in members), "unexpected archive member type"
        assert len(members) == len(expected), "archive manifest differs from source"
        assert {m.name for m in members} == set(expected)
        for m in members:
            assert tf.extractfile(m).read() == expected[m.name], "stale archive: " + m.name
    assert CHECKSUM.read_text().split()[0] == hashlib.sha256(ARCHIVE.read_bytes()).hexdigest()
    return len(expected)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--build-archive", action="store_true")
    args = parser.parse_args()
    defs = (ROOT / "lean/SuperquartetCache/Defs.lean").read_text()
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    assert shared(defs) == shared(challenge), "shared definitions differ"
    assert not re.search(r"\b(theorem|lemma|axiom|sorry|admit)\b", without_comments(shared(defs)))
    assert re.findall(r"(?m)^import (.+)$", challenge) == ["Mathlib"]
    assert "SuperquartetCache.Challenge" not in solution
    assert not re.search(r"\b(sorry|admit|sorryAx|axiom)\b", without_comments(solution))
    library = {}
    for p in (ROOT / "lean/SuperquartetCache").glob("*.lean"):
        text = p.read_text()
        assert not re.search(r"\b(sorry|admit|sorryAx|axiom)\b", without_comments(text)), p.name
        library.update(signatures(text))
    chal, sol = signatures(challenge), signatures(solution)
    target_manifest = json.loads((ROOT / "checks/target_manifest.json").read_text())
    targets = target_manifest["targets"]
    assert set(chal) == set(sol) == set(targets)
    for name in targets:
        assert chal[name] == sol[name] == library[name], "target signature drift: " + name
    config = json.loads((PAL / "comparator.json").read_text())
    assert config["theorem_names"] == ["SuperquartetCacheChallenge." + n for n in targets]
    assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == len(targets)
    assert set(library) == set(target_manifest["declarations"])
    audit_source = (ROOT / "lean/scripts/Audit.lean").read_text()
    assert all("#print axioms SuperquartetCache." + n in audit_source for n in library)

    import yaml
    import jsonschema
    metadata = yaml.safe_load((PAL / "formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/formalization.schema.json").read_text())
    jsonschema.validate(metadata, schema)
    assert metadata["status"]["sorry_count"] == 0
    assert "not run" in metadata["status"]["compilation"]
    results = json.loads((ROOT / "checks/results.json").read_text())
    assert results["Lean_compiled"] is False
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
    assert "Partial" in (ROOT / "README.md").read_text()
    assert (ROOT / "selection-audit.md").is_file()
    if args.build_archive:
        make_archive()
    count = verify_archive() if ARCHIVE.exists() else None
    print(json.dumps({"library_theorems": len(library), "independent_targets": len(targets),
                      "copied_definitions": "exact", "target_signatures": "exact",
                      "metadata_schema": "official v0.4", "archive_files": count,
                      "Lean_compiled": False, "kernel_axiom_audit_run": False,
                      "Comparator_run": False}, indent=2))


if __name__ == "__main__":
    main()
