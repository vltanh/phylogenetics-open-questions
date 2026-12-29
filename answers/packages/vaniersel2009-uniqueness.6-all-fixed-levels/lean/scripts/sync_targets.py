"""Derive matching Challenge and Solution exports from the proof modules."""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "AllLevelsAPX"
OUT = ROOT / "palomar" / "AllLevelsAPX"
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
        match = re.search(r"^theorem " + re.escape(name) + r"\b(.+?) :=(?: by\b|\n)", text, re.M | re.S)
        assert match and "\ntheorem " not in match[1], name
        signature = " ".join(filter(None, (row["binders"], match[1].strip())))
        yield name, signature, arguments(signature), row["module"] == "Main"


def render():
    headers = list(entries())
    for kind in ("Challenge", "Solution"):
        library = "AllLevelsAPX"
        source = library if kind == "Solution" else library + ".SourceDefs"
        body = f"module\n\npublic import {source}\n\n@[expose] public section\n\n"
        for local in (True, False):
            if local and kind == "Solution":
                continue
            ns = library if local else library + "Challenge"
            body += f"namespace {ns}\nopen AllLevelsAPX Finset\nopen scoped Classical BigOperators\n\n"
            for name, signature, args, exported in headers:
                if exported != local:
                    continue
                body += f"theorem {name} {signature} := by\n"
                term = f"exact AllLevelsAPX.{name} {args}".rstrip()
                body += "  " + (term if kind == "Solution" else "sorry") + "\n\n"
            body += f"end {ns}\n\n"
        yield OUT / (kind + ".lean"), body.rstrip() + "\n"
    config = {
        "challenge_module": "AllLevelsAPX.Challenge",
        "solution_module": "AllLevelsAPX.Solution",
        "theorem_names": [("AllLevelsAPX." if exported else "AllLevelsAPXChallenge.") + name
                          for name, _, _, exported in headers],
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
