#!/usr/bin/env python3
"""Synchronize independent Palomar definitions, theorem statements and proofs."""

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NS = "ShortEdge"
CNS = NS + "Challenge"
MODULES = ["Probability", "Fitch", "Barrier", "Sharp", "Accuracy", "Targets"]


def body(text):
    return text.split("namespace " + NS + "\n", 1)[1].rsplit("end " + NS, 1)[0]


def clean(text):
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def artifacts():
    definitions = (ROOT / NS / "Defs.lean").read_text()
    modules = [(ROOT / NS / (module + ".lean")).read_text() for module in MODULES]
    targets = re.findall(r"^-- TARGET (\w+)\n(.*?)^-- END TARGET\s*$",
                         modules[-1], re.M | re.S)
    statements = []
    for name, block in targets:
        start = re.search(r"\btheorem\s+" + re.escape(name) + r"\b", block)
        signature = block[start.start():].split(":= by", 1)[0].rstrip()
        assert ":=" not in signature
        statements.append((name, signature))
    names = [name for name, _ in statements]
    assert len(names) == len(set(names)) == 21
    shared_defs = set(re.findall(r"^(?:def|abbrev|structure|inductive)\s+(\w+)", definitions, re.M))
    proof_defs = set(re.findall(r"^(?:def|abbrev|structure|inductive)\s+(\w+)",
                                "\n".join(modules), re.M)) - shared_defs
    for name, signature in statements:
        for proof_def in proof_defs:
            assert not re.search(r"\b" + proof_def + r"\b", signature), (
                name, "Challenge header uses a definition absent from shared Defs", proof_def)
    base = "import Mathlib\n\nnamespace " + CNS + "\n" + body(definitions)
    challenge = base + "\nopen Finset\nnoncomputable section\nvariable {A : Type*} [Fintype A] [DecidableEq A]\n\n" + "\n".join(
        signature + " := by\n  sorry\n" for _, signature in statements
    ) + "\nend\n\nend " + CNS + "\n"
    solution = base + "\n".join(body(module) for module in modules) + "\nend " + CNS + "\n"
    comparator = {
        "challenge_module": NS + ".Challenge", "solution_module": NS + ".Solution",
        "theorem_names": [CNS + "." + name for name in names], "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import " + NS + ".Main\n\n" + "\n".join(
        "#print axioms " + NS + "." + name for name in names
    ) + "\n"
    outputs = {
        ROOT / "palomar" / NS / "Challenge.lean": challenge,
        ROOT / "palomar" / NS / "Solution.lean": solution,
        ROOT / "palomar" / NS / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        ROOT / "scripts" / "Audit.lean": audit,
    }
    for label, source in [("definitions", definitions), *zip(MODULES, modules), ("solution", solution)]:
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", clean(source)), label
    assert len(re.findall(r"\bsorry\b", clean(challenge))) == len(names)
    return outputs, names


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    outputs, names = artifacts()
    for target, content in outputs.items():
        if args.check:
            assert target.read_text() == content, f"Out of sync: {target}"
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(content)
    print(f"PASS: {len(names)} exact targets; independent definition copies and source scans. Lean uncompiled.")


if __name__ == "__main__":
    main()
