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
PALOMAR = LEAN / "palomar/WatermanCandidates"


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
    assert headers(challenge) == headers(solution)
    comparator = json.loads((PALOMAR / "comparator.json").read_text())
    targets = json.loads((ROOT / "checks/targets.json").read_text())
    expected = ["WatermanCandidatesChallenge." + x["theorem"] for x in targets]
    assert comparator["theorem_names"] == expected
    assert set(headers(challenge)) == {x["theorem"] for x in targets}
    assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == len(targets)
    for p in list((LEAN / "WatermanCandidates").glob("*.lean")) + [PALOMAR / "Solution.lean"]:
        code = without_comments(p.read_text())
        assert not re.search(r"\b(sorry|admit|axiom)\b", code), str(p)
    fidelity = json.loads((ROOT / "checks/target-fidelity.json").read_text())
    for name, expected in fidelity["original_headers"].items():
        base = PALOMAR if name in {"Challenge.lean", "Solution.lean"} else LEAN / "WatermanCandidates"
        assert headers((base / name).read_text()) == expected, name
    for name, record in fidelity["configuration"].items():
        assert hashlib.sha256((LEAN / name).read_bytes()).hexdigest() == record["current_sha256"]
        if name != "lakefile.toml":
            assert record["original_sha256"] == record["current_sha256"]
    expected_sources = json.loads((ROOT / "checks/lean-source-sha256.json").read_text())
    current_sources = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in sorted(LEAN.rglob("*.lean")) if ".lake" not in p.relative_to(LEAN).parts}
    assert current_sources == expected_sources
    receipt = json.loads((ROOT / "checks/kernel-verification.json").read_text())
    assert receipt["source_manifest_sha256"] == hashlib.sha256(
        (ROOT / "checks/lean-source-sha256.json").read_bytes()).hexdigest()
    assert receipt["comparator"]["targets"] == len(targets)
    assert receipt["comparator"]["nanoda"] and receipt["comparator"]["lean_default"]
    replay = (ROOT / receipt["comparator"]["log"]).read_text()
    assert "nanoda kernel accepts the solution" in replay
    assert "Lean default kernel accepts the solution" in replay
    assert "Your solution is okay!" in replay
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
