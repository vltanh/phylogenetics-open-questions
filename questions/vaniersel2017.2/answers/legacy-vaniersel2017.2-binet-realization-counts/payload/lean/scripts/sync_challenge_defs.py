#!/usr/bin/env python3
"""Reproduce the theorem-free Challenge model and paired target statements.

--check performs a byte comparison without changing files. No Lean invocation.
"""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODEL = ROOT / "BinetCounts"
DEST = ROOT / "palomar" / "BinetCounts"


def segment(filename, first, stop):
    source = (MODEL / filename).read_text()
    begin = source.index(first)
    return source[begin:source.index(stop, begin)].rstrip()


def shared_definitions():
    pieces = [
        segment("Defs.lean", "namespace BinetCounts", "end BinetCounts")
        + "\nend BinetCounts",
        "namespace BinetCounts\n\nvariable {α β : Type}",
        segment("SeriesBridge.lean", "def LowReduced", "/-- A network is a terminal"),
        segment("Signatures.lean", "structure Signature", " theorem Signature.ext'"),
        segment("Signatures.lean", " def Signature.zero", " theorem Signature.series_assoc"),
        segment("Signatures.lean", " def seriesSum", " theorem seriesSum_append"),
        segment("Signatures.lean", " def Net.signature", " @[simp] theorem Side.single_signature"),
        segment("Signatures.lean", " def SerialTree.signatures", "/-- The actual binet relation"),
        segment("Assemblies.lean", "def BTree.slots", "@[simp] theorem nil_mem_slots"),
        segment("Assemblies.lean", "def BTree.Ordered", "/-- Fresh-largest-leaf"),
        segment("SerialCounts.lean", "variable (F H", " theorem treeWord_length"),
        segment("SerialCounts.lean", "abbrev RootChoices", " def splitRoot"),
        "end BinetCounts",
    ]
    return "\n\n".join(pieces) + "\n"


def outputs():
    targets = json.loads((ROOT / "scripts" / "targets.json").read_text())
    challenge = (
        "module\n\npublic import Mathlib\n\n"
        "/-! Independent structural checkpoint challenge. The statements concern the\n"
        "explicit grammar below, not the unproved global prescribed-profile count.\n"
        "Only theorem placeholders in this challenge use sorry. -/\n\n"
        "@[expose] public section\n\n-- BEGIN SHARED DEFINITIONS\n"
        + shared_definitions() + "-- END SHARED DEFINITIONS\n\n"
        "namespace BinetCountsChallenge\n\nopen BinetCounts\n\n"
    )
    solution = (
        "module\n\npublic import BinetCounts.Main\n\n"
        "/-! Same statements as Challenge, with structural proof-source witnesses.\n"
        "Uncompiled draft: kernel acceptance has not been asserted. -/\n\n"
        "@[expose] public section\n\nnamespace BinetCountsChallenge\n\n"
        "open BinetCounts\n\n"
    )
    for target in targets:
        declaration = "/-- " + target["paper"] + " -/\n" + target["statement"]
        challenge += declaration + " := by\n  sorry\n\n"
        solution += declaration + " := by\n" + target["proof"] + "\n\n"
    challenge += "end BinetCountsChallenge\n"
    solution += "end BinetCountsChallenge\n"
    audit = "module\n\nimport BinetCounts.Solution\n\n"
    audit += "-- Run only after compilation; this is an audit script, not a receipt.\n"
    for target in targets:
        name = target["statement"].split()[1]
        audit += f"#print axioms BinetCountsChallenge.{name}\n"
    return {DEST / "Challenge.lean": challenge, DEST / "Solution.lean": solution,
            ROOT / "scripts" / "Audit.lean": audit}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, expected in outputs().items():
        if args.check:
            assert path.read_text() == expected, f"generated file differs: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    print("Challenge definitions, paired statements and audit script agree.")


if __name__ == "__main__":
    main()
