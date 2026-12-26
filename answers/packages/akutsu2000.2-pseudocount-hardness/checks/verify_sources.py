#!/usr/bin/env python3
"""Static package/statement checks. This never invokes Lean or a compiler."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar/AkutsuPseudocount"


def headers(text):
    return {m.group(1): " ".join(m.group(2).split())
            for m in re.finditer(r"^theorem\s+(\w+)\s+([\s\S]*?)\s*:=\s*by", text, re.M)}


def without_comments(text):
    return re.sub(r"/\-[\s\S]*?\-/|--[^\n]*", "", text)


def main():
    subprocess.run([sys.executable, str(LEAN / "scripts/sync_challenge_defs.py"), "--check"], check=True)
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    assert re.findall(r"^import\s+(.+)$", challenge, re.M) == ["Mathlib"]
    assert re.findall(r"^import\s+(.+)$", solution, re.M) == ["AkutsuPseudocount"]
    # Structures live in the SAME qualified namespace in the two independently
    # compiled environments. Solution imports them instead of redeclaring a
    # structurally similar but different type in the challenge namespace.
    assert not re.search(r"^(?:noncomputable\s+)?(?:structure|class|inductive|def|abbrev)\s", solution, re.M)
    assert "namespace" not in challenge.split("-- BEGIN SHARED DEFINITIONS", 1)[0]
    assert headers(challenge) == headers(solution)
    comparator = json.loads((PALOMAR / "comparator.json").read_text())
    targets = json.loads((ROOT / "checks/targets.json").read_text())
    expected = ["AkutsuPseudocountChallenge." + x["theorem"] for x in targets]
    assert comparator["theorem_names"] == expected
    assert set(headers(challenge)) == {x["theorem"] for x in targets}
    # Each wrapper is copied from the actual library theorem signature.
    # This is a textual audit, not a Lean type check.
    for target in targets:
        module = target["module"].replace(".", "/") + ".lean"
        library = target["library"].removeprefix("AkutsuPseudocount.")
        source = (LEAN / module).read_text()
        match = re.search(r"^theorem\s+" + re.escape(library) +
                          r"\s+([\s\S]*?)\s*:=\s*by", source, re.M)
        assert match is not None, target
        assert headers(challenge)[target["theorem"]] == " ".join(match[1].split()), target
    assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == len(targets)
    for p in list((LEAN / "AkutsuPseudocount").glob("*.lean")) + [PALOMAR / "Solution.lean"]:
        code = without_comments(p.read_text())
        assert not re.search(r"\b(sorry|admit|axiom)\b", code), str(p)
    files = sorted(p for p in ROOT.rglob("*") if p.is_file() and
                   not any(part in {".lake", "__pycache__"} for part in p.relative_to(ROOT).parts) and
                   (p.suffix in {".lean", ".toml", ".json", ".yaml", ".tex", ".py", ".md"}
                    or p.name in {"lean-toolchain", "LICENSE"}) and
                   p.name not in {"source-fingerprints.json", "SUBMISSION.json"})
    report = {"static_checks": "passed", "independent_targets": len(targets),
              "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                                for p in files}}
    (ROOT / "checks/source-fingerprints.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "source_sha256"}, indent=2))


if __name__ == "__main__":
    main()
