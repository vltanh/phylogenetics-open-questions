#!/usr/bin/env python3
"""Static package audit; never invokes Lean, Lake, or Comparator."""
from pathlib import Path
import json
import re
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "palomar/GeneratorGrowth"
DEFS = ROOT / "GeneratorGrowth/Defs.lean"


def strip_comments(s):
    # Nested Lean block comments are removed without treating code as executable.
    out, i, depth = [], 0, 0
    while i < len(s):
        if s.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and s.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif s.startswith("--", i):
            j = s.find("\n", i)
            i = len(s) if j < 0 else j
        else:
            out.append(s[i])
            i += 1
    assert depth == 0, "Unclosed block comment"
    return "".join(out)


def header(text, name):
    match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by", text, re.M)
    assert match, f"Missing theorem {name}"
    return match.group(0)


def main():
    challenge = (PACKAGE / "Challenge.lean").read_text()
    solution = (PACKAGE / "Solution.lean").read_text()
    canonical, targets = challenge.split("\n-- BEGIN CHALLENGE TARGETS\n", 1)
    assert canonical.rstrip() == DEFS.read_text().rstrip(), "Canonical definitions differ"
    assert not re.search(r"^\s*(theorem|lemma|axiom)\s", strip_comments(canonical), re.M)
    imports = re.findall(r"^import\s+(.+)$", canonical, re.M)
    assert imports == ["Mathlib"], imports
    config = json.loads((PACKAGE / "comparator.json").read_text())
    names = [n.removeprefix("GeneratorGrowthChallenge.") for n in config["theorem_names"]]
    assert len(names) == len(set(names)) == 12
    assert len(re.findall(r"\bsorry\b", strip_comments(targets))) == 12
    library = "\n".join(p.read_text() for p in (ROOT / "GeneratorGrowth").glob("*.lean"))
    for name in names:
        assert header(library, name) == header(targets, name) == header(solution, name), name
        assert "exact GeneratorGrowth." + name in solution
    files = list((ROOT / "GeneratorGrowth").glob("*.lean")) + [PACKAGE / "Solution.lean"]
    for path in files:
        code = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|native_decide|sorryAx)\b", code), path
        assert not re.search(r"^\s*(axiom|unsafe)\b", code, re.M), path
    metadata = yaml.safe_load((PACKAGE / "formalization.yaml").read_text())
    schema = json.loads((PACKAGE / "formalization-v0.4.schema.json").read_text())
    jsonschema.validate(metadata, schema)
    aligned = [row["lean"] for row in metadata["alignment"]["statements"]]
    assert aligned == config["theorem_names"]
    assert metadata["status"]["sorry_count"] == 0
    assert "uncompiled" in metadata["review"]["status"]
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    assert manifest["name"] == "GeneratorGrowth"
    assert (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    report = {"status": "passed", "targets": len(names),
              "definitions_match": True, "theorem_headers_match": True,
              "library_and_solution_hole_scan": "clean",
              "metadata_schema": "v0.4", "lean_kernel_or_comparator_run": False}
    (ROOT.parent / "checks/package-audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
