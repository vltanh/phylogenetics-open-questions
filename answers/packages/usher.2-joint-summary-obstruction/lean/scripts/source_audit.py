#!/usr/bin/env python3
"""Synchronize and check independent Palomar statements; never runs Lean."""
import argparse
import hashlib
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1]
ROOT = LEAN.parent
PALOMAR = LEAN / "palomar" / "JointSummary"
TARGETS = [
    ("Recursion", "fitch_eq_sankoff", "t p"),
    ("Recursion", "reference_context_score", "t"),
    ("Projection", "histogram_equal", "S i hi pattern"),
    ("Projection", "signatures_equal", "n"),
    ("Recursion", "signedStats_succ", "base k"),
    ("Recursion", "plainStats_succ", "base k"),
    ("Main", "base_stats", ""),
    ("Main", "rank_reversal", "k"),
    ("Main", "no_summary_decoder", "k"),
    ("Main", "no_summary_rank_decoder", "k"),
    ("Main", "repeated_rank_reversal", "k m"),
]


def statement(module, name):
    content = (LEAN / "JointSummary" / f"{module}.lean").read_text()
    start = re.search(rf"\btheorem\s+{re.escape(name)}\b", content)
    assert start, (module, name)
    end = content.index(":=", start.start())
    return content[start.start():end].rstrip()


def expected_files():
    definitions = (LEAN / "JointSummary" / "Defs.lean").read_text()
    header = "\nnamespace JointSummaryChallenge\nopen JointSummary\nopen scoped BigOperators\n\n"
    challenge = definitions + header
    solution = "import JointSummary.Main\n\nopen scoped Classical\n" + header
    for module, name, args in TARGETS:
        s = statement(module, name)
        challenge += s + " := by sorry\n\n"
        solution += s + f" := by\n  exact JointSummary.{name} {args}\n\n"
    challenge += "end JointSummaryChallenge\n"
    solution += "end JointSummaryChallenge\n"
    comparator = {
        "challenge_module": "JointSummary.Challenge",
        "solution_module": "JointSummary.Solution",
        "theorem_names": [f"JointSummaryChallenge.{n}" for _, n, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {"Challenge.lean": challenge, "Solution.lean": solution,
            "comparator.json": json.dumps(comparator, indent=2) + "\n"}


def without_comments(text):
    # Nested Lean block comments are handled explicitly.
    out, i, level = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            level += 1; i += 2
        elif level and text.startswith("-/", i):
            level -= 1; i += 2
        elif level:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i]); i += 1
    assert level == 0
    return "".join(out)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    files = expected_files()
    for name, content in files.items():
        path = PALOMAR / name
        if args.write:
            path.write_text(content)
        assert path.read_text() == content, f"out of sync: {path}"
    source_files = list((LEAN / "JointSummary").glob("*.lean")) + [PALOMAR / "Solution.lean"]
    for path in source_files:
        stripped = without_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", stripped), path
    challenge = without_comments((PALOMAR / "Challenge.lean").read_text())
    assert challenge.count("by sorry") == len(TARGETS)
    assert re.findall(r"^import\s+(.+)$", challenge, re.M) == ["Mathlib"]
    import yaml
    import jsonschema
    meta = yaml.safe_load((PALOMAR / "formalization.yaml").read_text())
    schema = json.loads((PALOMAR / "v0.4.schema.json").read_text())
    jsonschema.validate(meta, schema)
    report = {
        "status": "passed", "check_type": "source and finite examples",
        "solution_admissions": 0, "challenge_holes": len(TARGETS),
        "snapshot_definitions_and_statements_match": True,
        "metadata_schema": "v0.4", "targets": [n for _, n, _ in TARGETS],
        "sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in source_files + [PALOMAR / "Challenge.lean"]},
    }
    (ROOT / "checks" / "source-audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "sha256"}, indent=2))


if __name__ == "__main__":
    main()
