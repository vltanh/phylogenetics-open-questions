#!/usr/bin/env python3
"""Source integrity checks only: no Lean elaboration or kernel validation."""
from pathlib import Path
import ast
from fractions import Fraction
import json
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sync_submission import ROOT, TARGETS, outputs


def linear_expression(text):
    """Parse the restricted rational-linear expressions in WitnessDefs exactly."""
    def visit(node):
        if isinstance(node, ast.Constant) and isinstance(node.value, int):
            return Fraction(node.value), Fraction(0)
        if isinstance(node, ast.Name) and node.id == "s":
            return Fraction(0), Fraction(1)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            a, b = visit(node.operand)
            return -a, -b
        if isinstance(node, ast.BinOp):
            a, b = visit(node.left)
            c, d = visit(node.right)
            if isinstance(node.op, ast.Add):
                return a+c, b+d
            if isinstance(node.op, ast.Sub):
                return a-c, b-d
            if isinstance(node.op, ast.Mult):
                assert b*d == 0, "Unexpected nonlinear source expression"
                return a*c, a*d+b*c
            if isinstance(node.op, ast.Div):
                assert d == 0 and c != 0
                return a/c, b/c
        raise AssertionError(f"Unrecognized source arithmetic: {ast.dump(node)}")
    return visit(ast.parse(text.strip(), mode="eval").body)


def strip_comments(text):
    # Sources use only unnested documentation comments.
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def main():
    for path, content in outputs().items():
        assert path.read_text() == content, str(path)
    source_files = sorted((ROOT / "JCFibres").glob("*.lean"))
    source_files.append(ROOT / "palomar/JCFibres/Solution.lean")
    for path in source_files:
        clean = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", clean), path
        assert not re.search(r"(?m)^import .*Challenge", clean), path
    for filename in ("Defs.lean", "WitnessDefs.lean"):
        clean = strip_comments((ROOT / "JCFibres" / filename).read_text())
        assert not re.search(r"(?m)^(theorem|lemma|axiom)\b", clean), filename
        for imported in re.findall(r"(?m)^import (\S+)", clean):
            assert imported in {"Mathlib", "JCFibres.Defs"}, imported
    challenge = (ROOT / "palomar/JCFibres/Challenge.lean").read_text()
    assert re.findall(r"(?m)^import (\S+)", challenge) == [
        "JCFibres.Defs", "JCFibres.WitnessDefs"]
    assert len(re.findall(r"\bsorry\b", strip_comments(challenge))) == len(TARGETS)
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    assert manifest["name"] == "JCFibres"
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert mathlib["inputRev"] == "v4.37.0-rc1"
    assert (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    metadata = (ROOT / "palomar/JCFibres/formalization.yaml").read_text()
    assert re.search(r"(?m)^version: v0\.4$", metadata), "Official dispatcher requires v0.4"
    witness_source = (ROOT / "JCFibres/WitnessDefs.lean").read_text()
    candidate_source = witness_source.split("def candidateAt", 1)[1].split("def validAt", 1)[0]
    source_rows = re.findall(r"⟨([^⟩]+)⟩", candidate_source)
    witness = json.loads((ROOT.parent / "checks/witness-exact.json").read_text())
    assert len(source_rows) == len(witness["candidates"]) == 6
    scalar_matches = 0
    for row, expected in zip(source_rows, witness["candidates"]):
        entries = row.split(",")
        assert len(entries) == len(expected) == 11
        for expr, (a, b) in zip(entries, expected):
            assert linear_expression(expr) == (Fraction(a), Fraction(b)), expr
            scalar_matches += 1
    sample_source = re.search(r"def sample : Params := ⟨([^⟩]+)⟩", witness_source).group(1)
    expected_sample = json.loads((ROOT.parent / "checks/six-example.json").read_text())["parameters"]
    assert [linear_expression(e)[0] for e in sample_source.split(",")] == list(map(Fraction, expected_sample))
    print(json.dumps({
        "proof_source_files_scanned": len(source_files),
        "matched_theorem_headers": len(TARGETS),
        "proof_source_admissions": 0,
        "proof_source_new_axioms": 0,
        "intentional_challenge_holes": len(TARGETS),
        "definition_only_challenge_imports": True,
        "pinned_dependency_manifest": True,
        "witness_scalar_source_matches": scalar_matches,
        "lean_compilation": "not run",
        "kernel_and_transitive_axiom_audit": "not run",
        "Comparator_and_NanoDa": "not run",
    }, indent=2))


if __name__ == "__main__":
    main()
