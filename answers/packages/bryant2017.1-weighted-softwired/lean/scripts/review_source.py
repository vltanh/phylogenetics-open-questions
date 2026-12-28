#!/usr/bin/env python3
"""Check source/statement fidelity without claiming to elaborate or kernel-check Lean."""

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BEGIN, END = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS\n"


def definitions(text):
    a, b = text.index(BEGIN), text.index(END) + len(END)
    assert text.count(BEGIN) == text.count(END) == 1
    return text[a:b]


def header(text, name):
    match = re.search(r"^theorem " + re.escape(name) + r"\b", text, re.M)
    assert match, f"Missing theorem {name}"
    return text[match.start():text.index(":= by", match.start())].strip()


def code_only(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def verify():
    target_map = json.loads((ROOT / "scripts/targets.json").read_text())
    challenge = (ROOT / "palomar/WeightedSoftwired/Challenge.lean").read_text()
    solution = (ROOT / "palomar/WeightedSoftwired/Solution.lean").read_text()
    defs = (ROOT / "WeightedSoftwired/Defs.lean").read_text()
    assert definitions(defs) == definitions(challenge), "Shared definitions changed"
    imports = re.findall(r"^import (.*)$", challenge, re.M)
    assert imports == ["Mathlib"], "Challenge may import only Mathlib"
    cfg = json.loads((ROOT / "palomar/WeightedSoftwired/comparator.json").read_text())
    targets = [name for names in target_map.values() for name in names]
    assert cfg["theorem_names"] == ["WeightedSoftwiredChallenge." + name for name in targets]
    assert cfg["enable_nanoda"] is True
    assert set(cfg["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    for module, names in target_map.items():
        library = (ROOT / "WeightedSoftwired" / (module + ".lean")).read_text()
        for name in names:
            assert header(library, name) == header(challenge, name) == header(solution, name), name
    files = list((ROOT / "WeightedSoftwired").glob("*.lean")) + [ROOT / "palomar/WeightedSoftwired/Solution.lean"]
    for file in files:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", code_only(file.read_text())), file
    assert len(re.findall(r"\bsorry\b", code_only(challenge))) == len(targets)
    report = {"source_review": "passed", "exact_statement_targets": len(targets),
              "copied_definitions": "identical", "proved_source_files_without_holes": len(files),
              "lean_compilation": "not run", "kernel_axiom_audit": "not run",
              "comparator": "not run", "nanoda": "not run"}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    verify()
