#!/usr/bin/env python3
"""Static statement/metadata/archive checks. Does not invoke Lean or certify proofs."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import zipfile

import jsonschema
import yaml

from package import ROOT, ARCHIVE, ARCHIVE_HASH, MANIFEST, digest, manifest_text, payload_paths

LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar/KimuraMimic"


def source_without_comments_or_strings(text: str) -> str:
    """Keep Lean tokens while removing nested comments and quoted strings."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append(" ")
            i += 2
        elif text.startswith("--", i):
            stop = text.find("\n", i)
            i = len(text) if stop < 0 else stop
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(" ")
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "Unclosed Lean block comment"
    return "".join(out)


def shared_block(text: str) -> str:
    begin, end = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS\n"
    assert text.count(begin) == text.count(end) == 1
    return text[text.index(begin):text.index(end) + len(end)]


def theorem_header(text: str, name: str) -> str:
    matches = list(re.finditer(r"^theorem " + re.escape(name) + r"\b", text, re.M))
    assert len(matches) == 1, f"Expected one theorem named {name}"
    start = matches[0].start()
    stop = text.index(":=", start)
    return re.sub(r"\s+", " ", text[start:stop]).strip()


def check_sources() -> list[dict]:
    targets = json.loads((ROOT / "submission/targets.json").read_text())
    assert len(targets) == 18 and len({t["name"] for t in targets}) == 18
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    defs = (LEAN / "KimuraMimic/Defs.lean").read_text()
    assert re.findall(r"^import (.+)$", challenge, re.M) == ["Mathlib"]
    assert re.findall(r"^import (.+)$", solution, re.M) == ["KimuraMimic.Main"]
    assert shared_block(defs) == shared_block(challenge), "Definition drift"
    for target in targets:
        name = target["name"]
        library = (LEAN / f"KimuraMimic/{target['module']}.lean").read_text()
        assert theorem_header(challenge, name) == theorem_header(solution, name), name
        assert theorem_header(challenge, name) == theorem_header(library, name), name
    forbidden = re.compile(r"\b(sorry|admit|axiom|sorryAx|native_decide)\b")
    for path in sorted(LEAN.rglob("*.lean")):
        if ".lake" in path.parts or path.name == "Challenge.lean":
            continue
        assert not forbidden.search(source_without_comments_or_strings(path.read_text())), str(path)
    ch = source_without_comments_or_strings(challenge)
    assert len(re.findall(r"\bsorry\b", ch)) == len(targets)
    assert not re.search(r"\b(admit|axiom|sorryAx|native_decide)\b", ch)
    config = json.loads((PALOMAR / "comparator.json").read_text())
    assert config["challenge_module"] == "KimuraMimic.Challenge"
    assert config["solution_module"] == "KimuraMimic.Solution"
    names = [f"KimuraMimicChallenge.{t['name']}" for t in targets]
    assert config["theorem_names"] == names
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    audit = (LEAN / "scripts/Audit.lean").read_text()
    for name in names:
        assert f"#print axioms {name}" in audit, name
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    mathlib = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    assert len(mathlib) == 1
    assert manifest["name"] == "KimuraMimic"
    assert mathlib[0]["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    print("PASS: identical definitions, 18 exact statement headers, admission scan, target and dependency pins")
    return targets


def check_metadata(targets: list[dict]) -> None:
    metadata = yaml.safe_load((PALOMAR / "formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/schema/formalization-v0.4.schema.json").read_text())
    jsonschema.Draft7Validator(schema).validate(metadata)
    assert metadata["status"]["sorry_count"] == 0
    assert metadata["status"]["sorry_in_definitions"] == 0
    assert "axioms" not in metadata["status"], "Unexecuted audit must not be reported as audited"
    assert metadata["alignment"]["status"] == "proof-draft-uncompiled"
    entries = metadata["alignment"]["statements"]
    assert [e["lean"] for e in entries] == [f"KimuraMimicChallenge.{t['name']}" for t in targets]
    assert all(e["status"] == "proof-draft-uncompiled" for e in entries)
    results = json.loads((ROOT / "checks/results.json").read_text())
    assert results["status"] == "passed" and results["lean_compiled"] is False
    assert results["source_classes"] == 8
    assert results["distinct_source_distributions"] == 8
    assert results["exact_literal_pattern_equalities"] == 256
    assert results["exact_fourier_equalities"] == 256
    assert results["strict_stochastic_symmetric_edge_matrices"] == 45
    assert results["strict_normalized_distributions"] == 10
    assert results["exact_family_pattern_equalities"] == 768
    assert results["exact_family_coordinate_checks"] == 3
    question = json.loads((ROOT / "question.json").read_text())
    assert question["question_id"] == "matsen2007.1"
    assert question["status"] == "Claimed"
    assert question["proof_status"] == "proof-draft-uncompiled"
    assert "edge-dependent" in question["scope"]
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
    print("PASS: offline v0.4 schema, honest uncompiled status, paper and saved exact-check report")


def check_archive() -> None:
    paths = payload_paths()
    expected_manifest = manifest_text(paths)
    assert MANIFEST.read_text() == expected_manifest, "Working files differ from manifest"
    assert ARCHIVE_HASH.read_text() == f"{digest(ARCHIVE.read_bytes())}  {ARCHIVE.name}\n"
    expected_paths = [*paths, MANIFEST]
    expected = {f"{ROOT.name}/{p.relative_to(ROOT).as_posix()}": p for p in expected_paths}
    with zipfile.ZipFile(ARCHIVE) as zf:
        assert len(zf.namelist()) == len(expected), "Duplicate or surplus archive entries"
        assert set(zf.namelist()) == set(expected), "Missing or surplus archive paths"
        assert zf.testzip() is None, "Invalid archive CRC"
        for name, path in expected.items():
            assert zf.read(name) == path.read_bytes(), name
            assert zf.getinfo(name).date_time == (2026, 11, 29, 0, 0, 0), name
    print(f"PASS: ZIP structure, {len(paths)} payload hashes, byte equality, and archive SHA-256")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", action="store_true", help="Also verify the generated archive")
    args = parser.parse_args()
    targets = check_sources()
    check_metadata(targets)
    if args.archive:
        check_archive()
    print("Lean was not invoked; these checks do not certify elaboration or proof correctness.")


if __name__ == "__main__":
    main()
