#!/usr/bin/env python3
"""Static checks for the reviewed Lean draft. Does not run Lean or certify proofs."""
from pathlib import Path
import hashlib
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"


def strip_comments(text):
    # Lean nested block comments; line comments are removed after that pass.
    out, i, depth = [], 0, 0
    while i < len(text):
        if text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text[i:i+2] == "--":
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "unclosed Lean comment"
    return "".join(out)


def main():
    spec = importlib.util.spec_from_file_location("palomar_sync", LEAN / "scripts/sync_palomar.py")
    sync = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync)
    rendered, definitions, lookup = sync.render()
    for relative, expected in rendered.items():
        assert (LEAN / relative).read_text() == expected, f"generated source drift: {relative}"

    proof_files = sorted((LEAN / "HolderMAP").glob("*.lean"))
    proof_files.append(LEAN / "palomar/HolderMAP/Solution.lean")
    forbidden = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide)\b")
    for path in proof_files:
        text = strip_comments(path.read_text())
        assert not forbidden.search(text), f"admission or unapproved construct in {path.name}"
        assert "HolderMAP.Challenge" not in text, "proof imports challenge"

    challenge = strip_comments((LEAN / "palomar/HolderMAP/Challenge.lean").read_text())
    assert len(re.findall(r"\bsorry\b", challenge)) == len(sync.TARGETS)
    defs_begin = (LEAN / "palomar/HolderMAP/Challenge.lean").read_text().split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]
    assert not re.search(r"\b(sorry|admit|axiom)\b", strip_comments(defs_begin))
    for relative in ["palomar/HolderMAP/Challenge.lean", "palomar/HolderMAP/Solution.lean"]:
        imports = re.findall(r"^import (.+)$", (LEAN / relative).read_text(), re.M)
        assert imports == ["Mathlib"], (relative, imports)

    config = json.loads((LEAN / "palomar/HolderMAP/comparator.json").read_text())
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert manifest["name"] == "HolderMAP"
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert mathlib["inputRev"] == "v4.37.0-rc1"
    assert (ROOT / "LICENSE").is_file()
    report = {
        "status": "passed static source audit; no Lean invocation",
        "proof_modules": len(proof_files) - 1,
        "shared_definitions": len(definitions),
        "selected_target_statements": len(sync.TARGETS),
        "library_declarations": len(lookup),
        "proof_source_admissions": 0,
        "custom_axioms": 0,
        "deliberate_challenge_holes": len(sync.TARGETS),
        "challenge_and_solution_imports": ["Mathlib"],
        "lean_compilation": "not run",
        "kernel_axiom_audit": "not run",
        "comparator": "not run",
        "nanoda": "not run",
        "external_submission": "not submitted",
        "source_sha256": {
            str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in proof_files + [LEAN / "palomar/HolderMAP/Challenge.lean"]
        },
    }
    (ROOT / "checks/source_audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "source_sha256"}, indent=2))


if __name__ == "__main__":
    main()
