#!/usr/bin/env python3
"""Static source consistency only; this does not invoke Lean or certify proofs."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "palomar" / "BlobAmplification"


def strip_comments(text):
    # Draft sources do not use nested block comments or strings with comment markers.
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"--[^\n]*", "", text)


def headers(text):
    return {
        m.group(1): re.sub(r"\s+", " ", m.group(0).split(" := by")[0]).strip()
        for m in re.finditer(r"theorem\s+(\w+)\b[\s\S]*? := by", strip_comments(text))
    }


def main():
    defs = (ROOT / "BlobAmplification" / "Defs.lean").read_text()
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    assert challenge.startswith(defs), "Challenge definitions differ from Defs.lean"
    assert not re.search(r"^import BlobAmplification", challenge, re.M)
    cfg = json.loads((PALOMAR / "comparator.json").read_text())
    names = [n.split(".")[-1] for n in cfg["theorem_names"]]
    ch, sh = headers(challenge), headers(solution)
    assert set(ch) == set(sh) == set(names)
    for name in names:
        assert ch[name] == sh[name], name
    files = sorted((ROOT / "BlobAmplification").glob("*.lean")) + [PALOMAR / "Solution.lean"]
    declarations = 0
    for path in files:
        raw = path.read_text()
        clean = strip_comments(raw)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", clean), path
        assert all(line.rstrip() == line for line in raw.splitlines()), path
        declarations += len(re.findall(r"(?m)^(?:noncomputable )?(?:def|abbrev|theorem|lemma)\s", clean))
    placeholders = len(re.findall(r"\bsorry\b", strip_comments(challenge)))
    assert placeholders == len(names)
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    assert manifest["name"] == "BlobAmplification"
    result = {
        "status": "passed",
        "kind": "static source consistency; not Lean verification",
        "proof_files": len(files),
        "declarations": declarations,
        "independent_statement_headers": len(names),
        "shared_definitions_identical": True,
        "proof_library_and_solution_admissions": 0,
        "intentional_challenge_placeholders": placeholders,
        "lean_compilation": "not run",
        "comparator": "not run",
        "nanoda": "not run",
    }
    (ROOT.parent / "checks" / "source_audit.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
