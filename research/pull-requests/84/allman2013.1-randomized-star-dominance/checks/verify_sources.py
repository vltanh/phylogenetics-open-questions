#!/usr/bin/env python3
"""Static source correspondence checks. Does not invoke Lean or its kernel."""
from pathlib import Path
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
PAL = LEAN / "palomar" / "StarBias"

def without_comments(text):
    """Remove nested Lean block comments and line comments for token scanning."""
    out = []
    i = depth = 0
    while i < len(text):
        if text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif not depth and text[i:i+2] == "--":
            i = text.find("\n", i)
            if i < 0:
                break
        else:
            if not depth:
                out.append(text[i])
            i += 1
    assert depth == 0
    return "".join(out)

def signatures(text):
    return {m.group(1): re.sub(r"\s+", " ", m.group(0)).strip()
            for m in re.finditer(r"(?m)^theorem\s+(\w+)\b[\s\S]*?:=", text)}

def main():
    subprocess.run([sys.executable, str(LEAN / "scripts/sync_challenge_defs.py"),
                    "--check"], check=True)
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    cs, ss = signatures(challenge), signatures(solution)
    assert cs == ss, "Challenge/Solution signature mismatch"
    config = json.loads((PAL / "comparator.json").read_text())
    names = [f"StarBiasChallenge.{n}" for n in cs]
    assert config["theorem_names"] == names
    assert len(names) == 20
    assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
    imports = re.findall(r"(?m)^(?:public )?import (.+)$", challenge)
    assert imports == ["Mathlib"], imports
    assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == 20
    forbidden = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b")
    checked = []
    for path in sorted(LEAN.rglob("*.lean")):
        if path.name == "Challenge.lean" or ".lake" in path.parts:
            continue
        clean = without_comments(path.read_text())
        assert not forbidden.search(clean), f"unexpected declaration in {path}"
        checked.append(str(path.relative_to(ROOT)))
    library = "\n".join(p.read_text() for p in (LEAN / "StarBias").glob("*.lean"))
    ls = signatures(library)
    for name in cs:
        assert name in ls, f"missing library proof: {name}"
        assert cs[name] == ls[name], f"library signature mismatch: {name}"
        assert f"exact StarBias.{name}" in solution
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert manifest["name"] == "StarBias"
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    print(json.dumps({"matching_targets": len(names), "proof_source_files": len(checked),
                      "status": "static source checks passed; Lean not compiled"}, indent=2))

if __name__ == "__main__":
    main()
