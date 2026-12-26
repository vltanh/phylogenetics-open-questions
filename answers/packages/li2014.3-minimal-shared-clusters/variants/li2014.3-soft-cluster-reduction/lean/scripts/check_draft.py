#!/usr/bin/env python3
"""Check literal definitions and target headers without invoking Lean.

This source consistency check does not elaborate or verify any Lean proof.
Run from any directory: python3 /path/to/lean/scripts/check_draft.py
"""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent.parent
PALOMAR = ROOT / "palomar" / "SoftCluster"
BLOCKS = [("Defs", "SHARED"), ("ExchangeDefs", "EXCHANGE"),
          ("QuotientDefs", "QUOTIENT"), ("GreedyDefs", "GREEDY")]


def block(text, tag):
    start = f"-- BEGIN {tag} DEFINITIONS"
    end = f"-- END {tag} DEFINITIONS"
    assert text.count(start) == text.count(end) == 1, tag
    return text[text.index(start):text.index(end) + len(end)]


def header(text, name):
    match = re.search(r"(?m)^\s*theorem " + re.escape(name) + r"\b", text)
    assert match, name
    start = text.index("theorem", match.start())
    stop = text.index(":=", start)
    return " ".join(text[start:stop].split())


def without_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def main():
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    config = json.loads((PALOMAR / "comparator.json").read_text())
    assert re.findall(r"(?m)^import\s+([^\n]+)", challenge) == ["Mathlib"]
    for module, tag in BLOCKS:
        canonical = (ROOT / "SoftCluster" / f"{module}.lean").read_text()
        assert block(canonical, tag) == block(challenge, tag), module
        assert not re.search(r"\b(?:theorem|axiom|sorry|admit)\b",
                             without_comments(block(canonical, tag))), module
    targets = config["theorem_names"]
    assert len(targets) == len(set(targets))
    source_texts = [(p, p.read_text()) for p in (ROOT / "SoftCluster").glob("*.lean")]
    for target in targets:
        name = target.removeprefix("SoftClusterChallenge.")
        assert target == "SoftClusterChallenge." + name
        assert header(challenge, name) == header(solution, name), name
        owners = [(p, text) for p, text in source_texts
                  if re.search(r"(?m)^\s*theorem " + re.escape(name) + r"\b", text)]
        assert len(owners) == 1, (name, owners)
        assert header(challenge, name) == header(owners[0][1], name), name
        assert "SoftCluster." + name in solution
    clean_challenge = without_comments(challenge)
    assert len(re.findall(r"\bsorry\b", clean_challenge)) == len(targets)
    audited = list((ROOT / "SoftCluster").glob("*.lean")) + [PALOMAR / "Solution.lean"]
    for path in audited:
        text = without_comments(path.read_text())
        assert not re.search(r"\b(?:sorry|admit)\b|(?m:^\s*(?:axiom|constant)\s)", text), path
    imports = {}
    for path, text in source_texts:
        imports[path.stem] = re.findall(r"(?m)^import SoftCluster\.([A-Za-z]+)$", text)
    def visit(node, stack):
        assert node not in stack, ("import cycle", stack, node)
        assert node in imports, ("missing module", node)
        for dependency in imports[node]:
            visit(dependency, stack + [node])
    visit("Main", [])
    print(json.dumps({
        "status": "PASS", "canonical_definition_blocks": len(BLOCKS),
        "exact_main_challenge_solution_headers": len(targets),
        "proof_development_holes_or_custom_axioms": 0,
        "intentional_challenge_holes": len(targets),
        "lean_compilation": "not run", "kernel_axiom_audit": "not run",
        "comparator": "not run", "nanoda": "not run"
    }, indent=2))


if __name__ == "__main__":
    main()
