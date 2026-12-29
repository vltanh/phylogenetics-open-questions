"""Regenerate or check the independent statement file and its proof wrappers."""

import argparse
import json
import re
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
LIB = "TransversalSTAR"
PROOF = LEAN / LIB
OUTPUT = LEAN / "palomar" / LIB
MAP = Path(__file__).with_name("target-map.json")


def args(stmt):
    s = stmt.strip()
    names = []
    while s[0] in "({[":
        d = {"(": ")", "{": "}", "[": "]"}[s[0]]
        lev = 1
        for i in range(1, len(s)):
            lev += (s[i] == s[0]) - (s[i] == d)
            if not lev:
                break
        if s[0] == "(":
            names.extend(s[1:i].split(":")[0].strip().split())
        s = s[i + 1 :].strip()
    assert s.startswith(":"), s
    return " ".join(names)


def statement_model():
    return (PROOF / "Defs.lean").read_text() + "\n"


def signatures():
    for item in json.loads(MAP.read_text()):
        code = (PROOF / (item["module"] + ".lean")).read_text()
        name = item["source"]
        start = re.search(r"^theorem " + re.escape(name) + r"\b", code, re.MULTILINE)
        header = code[: start.start()].split("namespace " + LIB + "\n", 1)[1]
        stack = [[]]
        for block in re.finditer(
            r"^((?:section|end)(?: \w+)?|variable [^\n]*(?:\n  [^\n]+)*)$",
            header,
            re.MULTILINE,
        ):
            line = block[1]
            if line.startswith("section"):
                stack.append([])
            elif line.startswith("end"):
                stack.pop()
            else:
                stack[-1].append(line)
        context = "\n".join(var for frame in stack for var in frame)
        statement = re.split(r" :=(?: by\b|\n)", code[start.end() :], maxsplit=1)[
            0
        ].rstrip()
        if item["target"] != name and name != "scalar_reweighting_impossible":
            context = ""
            head = {
                "depth_after_literal_pruning":
                    "{σ α : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]",
                "projection_formula":
                    "{σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]",
                "star_literal_average":
                    "{σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]",
                "uniformChoice_region":
                    "{σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]",
                "risk_decomposition": "{Ω U : Type*} [Fintype Ω] [Fintype U]",
                "contrast_domination": "{Ω U K : Type*} [Fintype Ω] [Fintype U] [Fintype K]",
                "pushforward_expectation":
                    "{Ω U τ : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]",
            }
            statement = " " + head[name] + "\n    " + statement.strip()
        statement = re.sub(r"\bTree\b", LIB + ".Tree", statement)
        assert "\ntheorem" not in statement, name
        yield item, context, statement


def body(solution):
    lines = [
        "open scoped BigOperators",
        "open " + LIB,
        "noncomputable section",
        "namespace " + LIB + "Challenge",
        "",
        "set_option linter.unusedSectionVars false",
    ]
    if not solution:
        lines.append("set_option warningAsError false")
    previous = None
    for item, context, statement in signatures():
        if previous != context:
            if previous is not None:
                lines += ["", "end"]
            lines += ["", "section"]
            if context:
                lines += ["", context]
            previous = context
        proof = (
            ("exact " + LIB + "." + item["source"] + " " + args(statement)).rstrip()
            if solution
            else "sorry"
        )
        lines += ["", "theorem " + item["target"] + statement + " := by", "  " + proof]
    lines += ["", "end", "", "end " + LIB + "Challenge", ""]
    return "\n".join(lines)


def generated():
    yield OUTPUT / "Challenge.lean", statement_model() + body(False)
    yield (
        OUTPUT / "Solution.lean",
        "module\n\npublic import "
        + LIB
        + "\n\n@[expose] public section\n\n"
        + body(True),
    )
    cfg = {
        "challenge_module": LIB + ".Challenge",
        "solution_module": LIB + ".Solution",
        "theorem_names": [
            LIB + "Challenge." + x["target"] for x in json.loads(MAP.read_text())
        ],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    yield OUTPUT / "comparator.json", json.dumps(cfg, indent=2) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    options = parser.parse_args()
    for path, source in generated():
        if options.check:
            assert path.read_text() == source, path
        else:
            path.write_text(source)
