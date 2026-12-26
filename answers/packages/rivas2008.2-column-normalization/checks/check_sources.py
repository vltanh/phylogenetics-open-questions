#!/usr/bin/env python3
"""Exact source synchronization and prohibited-hole checks; no Lean execution."""
from pathlib import Path
import json
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "lean/palomar/ColumnNormalization"
gen = runpy.run_path(str(ROOT / "lean/scripts/package_sources.py"))
DECL, erase_proofs = gen["DECL"], gen["erase_proofs"]


def strip_comments(s):
    s = re.sub(r"/\-[\s\S]*?\-/", "", s)
    return re.sub(r"--[^\n]*", "", s)


def statements(s):
    declarations = list(DECL.finditer(s))
    result = {}
    for i, d in enumerate(declarations):
        if d.group(1) not in {"theorem", "lemma"}:
            continue
        end = declarations[i+1].start() if i+1 < len(declarations) else len(s)
        block = s[d.start():end]
        name = re.search(r"\b(?:theorem|lemma)\s+(\w+)", block).group(1)
        result[name] = re.sub(r"\s+", " ", block[:block.index(":=")]).strip()
    return result


def main():
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    cs, ss = statements(challenge), statements(solution)
    assert cs == ss and cs
    for s in (challenge, solution):
        assert s.startswith("module\n\npublic import Mathlib\n")
        assert "import ColumnNormalization." not in s
        assert "open scoped BigOperators Classical" in s
    ch, _ = erase_proofs(challenge, marker="PROOF\n")
    so, _ = erase_proofs(solution, marker="PROOF\n")
    norm = lambda s: re.sub(r"\s+", " ", strip_comments(s)).strip()
    assert norm(ch) == norm(so), "Definitions or declaration order differ"
    assert challenge.count("\n  sorry\n") == len(cs)
    for path in list((ROOT / "lean/ColumnNormalization").glob("*.lean")) + [PALOMAR / "Solution.lean"]:
        s = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", s), path
    config = json.loads((PALOMAR / "comparator.json").read_text())
    assert set(config["theorem_names"]) == {"ColumnNormalizationChallenge."+n for n in cs}
    assert config["definition_names"] == [], "These are definitions, not definition holes"
    assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    # Reconstruct both files from their current source modules, without mutating them.
    header = "module\n\npublic import Mathlib\n\n@[expose] public noncomputable section\nopen scoped BigOperators Classical\n\nnamespace ColumnNormalizationChallenge\n"
    expected_ch, expected_so = header, header
    for module in gen["MODULES"]:
        body = gen["body"](module)
        prefix = f"\n/- Source module: {module}. -/\nsection {module}\n\n"
        suffix = f"\nend {module}\n"
        expected_so += prefix+body+suffix
        expected_ch += prefix+erase_proofs(body)[0]+suffix
    ending = "\nend ColumnNormalizationChallenge\n"
    assert solution == expected_so+ending
    assert challenge == expected_ch+ending
    manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
    assert next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    report = {"status": "PASS", "matched_targets": len(cs), "solution_holes": 0,
              "challenge_holes": len(cs), "definition_holes": 0,
              "definitions_copied_exactly": True}
    (ROOT / "checks/source_results.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
