"""Derive matching Challenge and Solution exports from the proof modules."""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "QuotaConsensus"
OUT = ROOT / "palomar" / "QuotaConsensus"
TABLE = Path(__file__).with_name("targets.json")


def arguments(signature):
    rest = signature.lstrip()
    explicit = []
    while rest[0] in "({[":
        last = {"(": ")", "{": "}", "[": "]"}[rest[0]]
        balance = 1
        for i, char in enumerate(rest[1:], 1):
            balance += int(char == rest[0]) - int(char == last)
            if balance == 0:
                break
        assert balance == 0, signature
        if rest[0] == "(":
            explicit.extend(rest[1:i].split(":")[0].split())
        rest = rest[i + 1:].lstrip()
    assert rest.startswith(":"), signature
    return " ".join(explicit)


def entries():
    for row in json.loads(TABLE.read_text()):
        text = (LIB / (row["module"] + ".lean")).read_text()
        name = row["target"]
        match = re.search(r"^theorem " + re.escape(name) + r"\b(.+?) := by\b", text, re.M | re.S)
        assert match and "\ntheorem " not in match[1], name
        signature = " ".join(filter(None, (row["binders"], match[1].strip())))
        yield name, signature, arguments(signature)


def render():
    headers = list(entries())
    for kind in ("Challenge", "Solution"):
        modules = ["QuotaConsensus." + x for x in ("Intersections", "QuotaDefs", "CostDefs")]
        if kind == "Solution":
            modules = ["QuotaConsensus"]
        imports = "".join("public import " + mod + "\n" for mod in modules)
        body = ("module\n\n" + imports + "\n@[expose] public section\n\n"
                "namespace QuotaConsensusChallenge\nopen QuotaConsensus Finset\n\n")
        for name, signature, args in headers:
            body += f"theorem {name} {signature} := by\n"
            term = f"exact QuotaConsensus.{name} {args}".rstrip()
            body += "  " + (term if kind == "Solution" else "sorry") + "\n\n"
        yield OUT / (kind + ".lean"), body + "end QuotaConsensusChallenge\n"
    config = {
        "challenge_module": "QuotaConsensus.Challenge",
        "solution_module": "QuotaConsensus.Solution",
        "theorem_names": ["QuotaConsensusChallenge." + name for name, _, _ in headers],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    yield OUT / "comparator.json", json.dumps(config, indent=2) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    options = parser.parse_args()
    for path, data in render():
        if options.check:
            assert path.read_text() == data, path
        else:
            path.write_text(data)
    print("The theorem exports match the library.")
