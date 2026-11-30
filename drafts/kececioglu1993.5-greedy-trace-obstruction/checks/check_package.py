#!/usr/bin/env python3
"""Source checks for the uncompiled Palomar draft; no Lean invocation."""

from __future__ import annotations

import json
from pathlib import Path
import re
import tomllib


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar" / "GreedyTrace"


def strip_comments(text: str) -> str:
    """Remove nested Lean block comments and line comments."""
    out = []
    depth = 0
    i = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "Unclosed Lean comment"
    return "".join(out)


def signatures(text: str) -> dict[str, str]:
    clean = strip_comments(text)
    result = {}
    for match in re.finditer(r"(?ms)^theorem\s+(\w+)(.*?)\s*:=\s*by\b", clean):
        result[match[1]] = " ".join(match[2].split())
    return result


def main() -> None:
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    c_sig, s_sig = signatures(challenge), signatures(solution)
    assert c_sig == s_sig and len(c_sig) == 5
    assert re.findall(r"(?m)^import (.+)$", challenge) == ["GreedyTrace.Defs"]
    assert re.findall(r"(?m)^import (.+)$", solution) == ["GreedyTrace.Main"]
    assert "Challenge" not in strip_comments(solution)
    defs = strip_comments((LEAN / "GreedyTrace" / "Defs.lean").read_text())
    assert not re.search(r"(?m)^(theorem|lemma|axiom)\b", defs)
    checked = []
    for source in sorted(LEAN.rglob("*.lean")):
        if ".lake" in source.relative_to(LEAN).parts or source.name == "Challenge.lean":
            continue
        clean = strip_comments(source.read_text())
        assert not re.search(r"\b(sorry|admit|axiom)\b", clean), source
        checked.append(str(source.relative_to(ROOT)))
    config = json.loads((PALOMAR / "comparator.json").read_text())
    assert config["theorem_names"] == [f"GreedyTraceClaims.{name}" for name in c_sig]
    assert config["challenge_module"] == "GreedyTrace.Challenge"
    assert config["solution_module"] == "GreedyTrace.Solution"
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    lake = tomllib.loads((LEAN / "lakefile.toml").read_text())
    assert lake["require"][0]["rev"] == "v4.37.0-rc1"
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert manifest["name"] == "GreedyTrace"
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["inputRev"] == "v4.37.0-rc1"
    metadata = (PALOMAR / "formalization.yaml").read_text()
    assert metadata.count("status: kernel-checked") == len(c_sig)
    assert "status: proved" not in metadata
    result = {
        "challenge_solution_signatures_match": True,
        "theorems": list(c_sig),
        "solution_sources_checked": checked,
        "solution_placeholders_found": 0,
        "challenge_placeholders": len(re.findall(r"\bsorry\b", strip_comments(challenge))),
        "canonical_definitions_only_in_challenge": True,
        "pinned_lean_mathlib": "v4.37.0-rc1",
        "lean_compiled": False,
        "axiom_audit_run": False,
        "palomar_run": False,
    }
    (ROOT / "checks" / "package_checks.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
