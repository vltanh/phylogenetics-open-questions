#!/usr/bin/env python3
"""Render a standalone challenge, exact source signatures, and source-proof solution."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ("Graph", "Probability", "Recovery")


def targets():
    answer = []
    for module in MODULES:
        text = (ROOT / "MultiSpam" / (module + ".lean")).read_text()
        for match in re.finditer(r"(?m)^theorem (\w+)\b", text):
            name = match.group(1)
            end = text.index(":= by", match.start())
            header = text[match.start():end].rstrip()
            if module == "Graph" or name in ("block_score_replace", "block_accepts_replace", "keep_iff_all_replacements"):
                paper = "Theorem 1: exact maximal complete-fiber rule and actual block replacement"
            elif module == "Probability":
                paper = "Theorem 2: direct finite iid law and retained-feature identity"
            elif name.startswith("dna_") or name == "all_high_margin_columns_kept":
                paper = "Theorem 3: sharp DNA feasibility and full retention"
            else:
                paper = "Proposition 4: classical JC and quartet branch inversion"
            answer.append(dict(name=name, module=module, header=header, paper=paper))
    return answer


def explicit_arguments(header, name):
    text = header[len("theorem " + name):]
    names, pos = [], 0
    closing = {"(": ")", "{": "}", "[": "]"}
    while pos < len(text):
        if text[pos].isspace():
            pos += 1
            continue
        if text[pos] == ":":
            return names
        opener = text[pos]
        if opener not in closing:
            raise ValueError((name, text[pos:pos + 40]))
        start, stack = pos + 1, [closing[opener]]
        pos += 1
        while stack:
            char = text[pos]
            if char in closing:
                stack.append(closing[char])
            elif char == stack[-1]:
                stack.pop()
            pos += 1
        if opener == "(":
            names.extend(text[start:pos - 1].split(":", 1)[0].split())
    raise ValueError(name)


def definitions():
    return (ROOT / "MultiSpam/Defs.lean").read_text().split("-- BEGIN DEFINITIONS\n", 1)[1].split("-- END DEFINITIONS", 1)[0]


def render():
    ts = targets()
    common = "open scoped BigOperators\nopen Classical\n\nnoncomputable section\n\n"
    challenge = ("module\n\npublic import Mathlib\n\n@[expose] public section\n\n" + common +
                 "namespace MultiSpam\n\n-- BEGIN DEFINITIONS\n" + definitions() +
                 "-- END DEFINITIONS\n\nend MultiSpam\n\nnamespace MultiSpamChallenge\n\nopen MultiSpam\n\n")
    solution = ("module\n\npublic import MultiSpam.Main\n\n@[expose] public section\n\n" + common +
                "namespace MultiSpamChallenge\n\nopen MultiSpam\n\n")
    for target in ts:
        name, header = target["name"], target["header"]
        challenge += header + " := by\n  sorry\n\n"
        solution += header + " := by\n  exact MultiSpam." + name + " " + " ".join(explicit_arguments(header, name)) + "\n\n"
    challenge += "end MultiSpamChallenge\nend\n"
    solution += "end MultiSpamChallenge\nend\n"
    comparator = dict(challenge_module="MultiSpam.Challenge", solution_module="MultiSpam.Solution",
                      theorem_names=["MultiSpamChallenge." + t["name"] for t in ts],
                      definition_names=[], permitted_axioms=["propext", "Quot.sound", "Classical.choice"],
                      enable_nanoda=True)
    return {"Challenge.lean": challenge, "Solution.lean": solution,
            "comparator.json": json.dumps(comparator, indent=2) + "\n"}


def main():
    out = ROOT / "palomar/MultiSpam"
    for name, text in render().items():
        (out / name).write_text(text)
    (ROOT / "scripts/targets.json").write_text(json.dumps(targets(), indent=2) + "\n")
    (ROOT / "scripts/Audit.lean").write_text("import MultiSpam.Solution\n\n" +
        "\n".join("#print axioms MultiSpamChallenge." + t["name"] for t in targets()) + "\n")
    print(f"Generated {len(targets())} targets; no Lean compiler was invoked.")


if __name__ == "__main__":
    main()
