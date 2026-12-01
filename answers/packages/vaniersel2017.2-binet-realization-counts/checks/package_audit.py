#!/usr/bin/env python3
"""Static package checks; deliberately does not claim Lean kernel verification."""
import importlib.util
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def without_comments(text):
    # Lean block comments nest. Keep strings, since no source strings carry audit tokens.
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end == -1 else end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "Unclosed Lean block comment"
    return "".join(out)


def audit():
    spec = importlib.util.spec_from_file_location("sync", LEAN / "scripts/sync_challenge_defs.py")
    sync = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync)
    for path, expected in sync.outputs().items():
        assert path.read_text() == expected, f"Generated definition/statement drift: {path}"
    targets = json.loads((LEAN / "scripts/targets.json").read_text())
    names = ["BinetCountsChallenge." + t["statement"].split()[1] for t in targets]
    comparator = json.loads((LEAN / "palomar/BinetCounts/comparator.json").read_text())
    assert comparator["theorem_names"] == names
    assert len(set(names)) == len(names) == 22
    proof_files = sorted((LEAN / "BinetCounts").glob("*.lean"))
    proof_files.append(LEAN / "palomar/BinetCounts/Solution.lean")
    for path in proof_files:
        clean = without_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b", clean), path
    challenge = without_comments((LEAN / "palomar/BinetCounts/Challenge.lean").read_text())
    assert len(re.findall(r"\bsorry\b", challenge)) == len(names)
    defs = challenge.split("namespace BinetCountsChallenge")[0]
    assert not re.search(r"\b(sorry|admit|axiom|theorem|lemma)\b", defs)
    assert re.findall(r"(?:public )?import ([\w.]+)", challenge) == ["Mathlib"]
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["inputRev"] == "v4.37.0-rc1"
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    metadata = (LEAN / "palomar/BinetCounts/formalization.yaml").read_text()
    for name in names:
        assert f'lean: "{name}"' in metadata
    assert "has not" in metadata and "compiled" in metadata and "partial" in metadata
    for filename in ["docs/paper.tex", "docs/research-notes.tex", "STATUS.md", "ALIGNMENT.md"]:
        assert (ROOT / filename).is_file()
    assert "Proposed Theorem" in (ROOT / "docs/research-notes.tex").read_text()
    return {
        "status": "passed",
        "scope": "static source/package audit only; no Lean compilation",
        "structural_targets": len(names),
        "proof_source_files_scanned": len(proof_files),
        "proof_holes_in_solution_and_dependencies": 0,
        "added_axiom_declarations": 0,
        "intentional_challenge_placeholders": len(names),
        "definition_copy_and_statement_identity": "passed",
        "kernel_verified": False,
        "comparator_executed": False,
    }


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
