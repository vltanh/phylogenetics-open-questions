#!/usr/bin/env python3
"""Synchronize independent Palomar statements; no Lean compiler is invoked."""
import argparse
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1]
OUT = LEAN / "palomar" / "RootOptimization"


def module_sources(modules):
    parts = []
    for name in modules:
        text = (LEAN / "RootOptimization" / f"{name}.lean").read_text()
        local_source = "\n".join(line for line in text.splitlines()
                                 if not line.startswith("import "))
        parts.append(local_source.strip())
    return "\n\n".join(parts)


def theorem_header(module, name):
    text = (LEAN / "RootOptimization" / f"{module}.lean").read_text()
    match = re.search(r"^theorem\s+" + re.escape(name) + r"\b([\s\S]*?)\s*:=\s*by\b", text, re.M)
    if not match:
        raise ValueError(f"Cannot find theorem {module}.{name}")
    return "theorem " + name + match.group(1).rstrip()


def arguments(header, name):
    rest = header[len("theorem " + name):].lstrip()
    result = []
    while rest and rest[0] in "({[":
        opening = rest[0]
        closing = {"(": ")", "{": "}", "[": "]"}[opening]
        stack = [closing]
        end = 1
        while stack:
            c = rest[end]
            if c in "({[":
                stack.append({"(": ")", "{": "}", "[": "]"}[c])
            elif c == stack[-1]:
                stack.pop()
            end += 1
        body = rest[1:end-1]
        if opening != "[":
            names = body.split(":", 1)[0].strip().split()
            result.extend(names)
        rest = rest[end:].lstrip()
    return " ".join(f"({x} := {x})" for x in result)


def outputs():
    targets = json.loads((OUT / "targets.json").read_text())
    common = "set_option autoImplicit false\n\nnamespace RootOptimizationChallenge\n\nopen RootOptimization\n\n"
    shared = ("-- BEGIN SHARED DEFINITIONS\n" + module_sources(("Defs", "FiveDefs")) +
              "\n-- END SHARED DEFINITIONS\n\n")
    challenge = ("import Mathlib\n\n"
                 "/- Independent statements. Intentional proof holes occur only in this file. -/\n\n"
                 + shared + common)
    proofs = module_sources(("Quartet", "Population", "Sampling", "MSC", "Amplification",
                            "FiveTaxon", "FiveBounds", "Consensus"))
    solution = "import Mathlib\n\n" + shared + proofs + "\n\n" + common
    for t in targets:
        h = theorem_header(t["module"], t["name"])
        challenge += "/-- " + t["source"] + " -/\n" + h + " := by\n  sorry\n\n"
        a = arguments(h, t["name"])
        solution += ("/-- " + t["source"] + " -/\n" + h +
                     " := by\n  exact RootOptimization." + t["name"] +
                     (" " + a if a else "") + "\n\n")
    challenge += "end RootOptimizationChallenge\n"
    solution += "end RootOptimizationChallenge\n"
    return {OUT / "Challenge.lean": challenge, OUT / "Solution.lean": solution}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    for path, expected in outputs().items():
        if args.check:
            if not path.exists() or path.read_text() != expected:
                raise SystemExit(f"Submission source differs: {path}")
        else:
            path.write_text(expected)
    print("Challenge/Solution definitions and all target headers match the source.")


if __name__ == "__main__":
    main()
