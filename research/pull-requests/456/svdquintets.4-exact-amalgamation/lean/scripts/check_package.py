#!/usr/bin/env python3
"""Enforce source packaging invariants. This is not a Lean elaborator or kernel."""
from pathlib import Path
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PKG = ROOT / "QuintetAmalgamation"
PAL = ROOT / "palomar/QuintetAmalgamation"


def code_only(text):
    """Mask Lean nested block comments, line comments and string literals."""
    out, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif quoted:
            if text[i] == "\\" and i + 1 < len(text):
                out.extend("  ")
                i += 2
            else:
                quoted = text[i] != '"'
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = len(text) if j < 0 else j
            out.extend(" " * (j - i))
            i = j
        elif text[i] == '"':
            quoted = True
            out.append(" ")
            i += 1
        else:
            out.append(text[i])
            i += 1
    assert depth == 0 and not quoted, "Unclosed comment or string"
    return "".join(out)


def signature(text, name):
    match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b[\s\S]*?(?=\s*:=)", code_only(text))
    assert match, f"Missing target theorem: {name}"
    return " ".join(match.group(0).split())


def main():
    subprocess.run([sys.executable, str(ROOT / "scripts/sync_challenge_defs.py"), "--check"], check=True)
    targets = json.loads((ROOT / "scripts/targets.json").read_text())
    config = json.loads((PAL / "comparator.json").read_text())
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    cc, sc = code_only(challenge), code_only(solution)
    imports = re.findall(r"(?m)^(?:public )?import\s+(\S+)", cc)
    assert imports == ["Mathlib"], f"Challenge imports are not standalone: {imports}"
    assert not re.search(r"\b(import all|axiom|unsafe|admit|native_decide)\b", cc)
    for auxiliary in ("kernelEquiv", "transferLinear", "kernelVector", "kernelCoeff", "blockMinimum", "allTrees", "centers", "size"):
        assert not re.search(r"(?m)^(?:noncomputable )?def " + auxiliary + r"\b", cc), auxiliary
    assert len(re.findall(r"\bsorry\b", cc)) == len(targets) == 17
    for path in list(PKG.glob("*.lean")) + [PAL / "Solution.lean"]:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", code_only(path.read_text())), path
    expected = ["QuintetAmalgamationChallenge." + item["name"] for item in targets]
    assert config["theorem_names"] == expected
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    for item in targets:
        name = item["name"]
        source = (PKG / (item["module"] + ".lean")).read_text()
        assert signature(challenge, name) == signature(solution, name) == signature(source, name), name
        call = "exact " + item["namespace"] + "." + name
        if item["arguments"]:
            call += " " + item["arguments"]
        assert call in sc, f"Solution wrapper changed: {name}"
    assert len(re.findall(r"(?m)^theorem ", cc)) == len(targets)
    assert len(re.findall(r"(?m)^theorem ", sc)) == len(targets)
    paper = (ROOT.parent / "docs/paper.tex").read_text()
    assert paper.count("\\begin{theorem}") == 4
    for item in targets:
        assert "\\label{" + item["tex_label"] + "}" in paper
    metadata = (PAL / "formalization.yaml").read_text()
    assert "GPT-6 Astra Pro" in metadata
    for name in expected:
        assert name in metadata, f"Missing metadata alignment: {name}"
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert mathlib["inputRev"] == "v4.37.0-rc1"
    assert (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    audit = (ROOT / "scripts/Audit.lean").read_text()
    required_imports = {"QuintetAmalgamation." + p.stem for p in PKG.glob("*.lean")}
    required_imports.add("QuintetAmalgamation.Solution")
    actual_imports = set(re.findall(r"(?m)^import all (\S+)", audit))
    assert required_imports == actual_imports, "Audit import coverage differs from library modules"
    for name in expected:
        assert name in audit
    print("PASS: 17 exact source/Challenge/Solution signatures; four numbered paper claims mapped")
    print("PASS: standalone minimal definitions; no proof holes outside Challenge; pinned dependencies")
    print("PASS: enforcing Audit covers all library modules and submission targets")
    print("SOURCE CHECK ONLY: Lean elaboration, finite kernel reductions, Audit, and Comparator were not executed")


if __name__ == "__main__":
    main()
