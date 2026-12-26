#!/usr/bin/env python3
"""Check independent target signatures and package contents."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar/TripleGain"


def without_comments(source):
    # Lean block comments can nest. Line comments end at the newline.
    out = []
    i = depth = 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif source.startswith("--", i):
            j = source.find("\n", i)
            i = len(source) if j < 0 else j
        else:
            out.append(source[i])
            i += 1
    assert depth == 0, "unclosed block comment"
    return "".join(out)


def statements(source):
    return {m.group(1): " ".join(m.group(0).split())
            for m in re.finditer(r"theorem\s+(\w+)\b.*? := by", without_comments(source), re.S)}


def main():
    subprocess.run([sys.executable, str(LEAN / "scripts/sync_challenge_defs.py"), "--check"],
                   check=True, stdout=subprocess.DEVNULL)
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    targets = json.loads((PALOMAR / "comparator.json").read_text())["theorem_names"]
    ch, sol = statements(challenge), statements(solution)
    library = {}
    for source in (LEAN / "TripleGain").glob("*.lean"):
        library.update(statements(source.read_text()))
    for target in targets:
        short = target.rsplit(".", 1)[1]
        assert ch[short] == sol[short] == library[short], target
    extra = LEAN / "palomar/AllOrders"
    names = json.loads((extra / "comparator.json").read_text())["theorem_names"]
    c = (extra / "Challenge.lean").read_text()
    p = (extra / "Solution.lean").read_text()
    assert names and targets and p == (LEAN / "TripleGain/AllOrders.lean").read_text()
    assert c[:c.index("theorem ")] == p[:p.index("theorem ")]
    expected = re.sub(r"(?ms)(^theorem .*? := by).*?(?=\n(?:theorem |omit |open Finset|end\n))",
                      r"\1\n  sorry\n", p)
    assert c.strip() == expected.strip()
    assert set(statements(c))==set(x.rsplit(".",1)[1] for x in names)
    assert len(re.findall(r"\bsorry\b",without_comments(c)))==len(names)

    assert not re.search(r"^import\s+.*Challenge", solution, re.M)
    checked = []
    for path in sorted(LEAN.rglob("*.lean")):
        if path.name == "Challenge.lean" or ".lake" in path.parts:
            continue
        tokens = without_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", tokens), path
        checked.append(str(path.relative_to(ROOT)))
    assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == len(targets)
    for rel in ["docs/paper.pdf", "docs/paper.tex", "README.md", "docs/FORMAL_ALIGNMENT.md",
                "docs/PRIOR_WORK.md", "docs/REVIEW.md", "checks/observed-checks.json",
                "lean/lean-toolchain",
                "lean/lake-manifest.json"]:
        assert (ROOT / rel).is_file(), rel
    print(json.dumps({"check_type": "source correspondence",
                      "targets": targets+names, "shared_definitions_exact": True,
                      "target_statement_text_exact": True,
                      "solution_library_placeholders": 0, "expected_challenge_holes": len(targets)+len(names),
                      "checked_source_files": checked,
                      "paper_sha256": hashlib.sha256((ROOT / "docs/paper.pdf").read_bytes()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
