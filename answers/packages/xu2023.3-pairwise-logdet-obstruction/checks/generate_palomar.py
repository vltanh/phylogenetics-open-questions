"""Derive matching Challenge and Solution exports from the proof modules."""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "lean"
LIB = ROOT / "PairwiseBlob"
OUT = ROOT / "palomar" / "PairwiseBlob"
TABLE = Path(__file__).with_name("target-map.json")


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
        src = row["source"]
        signatures = re.finditer(r"^theorem ([.\w]+)\b", text, re.M | re.S)
        def qualified(match):
            stack = []
            for verb, part in re.findall(r"^(namespace|end) ([.\w]+)", text[:match.start()], re.M):
                if verb == "namespace":
                    stack.append(part)
                else:
                    assert stack.pop() == part
            return ".".join([x for v in stack for x in v.split(".")][1:] + [match[1]])
        stmt, = [m for m in signatures if src == qualified(m)]
        sig = re.split(r" :=(?: by\b|\n)", text[stmt.end():], maxsplit=1)[0]
        assert "\ntheorem " not in sig, src
        signature = " ".join(filter(None, (row["binders"], sig.strip())))
        yield row["target"], signature, arguments(signature), src


def statement(name, signature):
    lines = []
    for line in f"theorem {name} {signature} := by".splitlines():
        while len(line) > 106:
            cuts = [m.start() for m in re.finditer(r"(?<=[}\])]) (?=[({\[])", line[:108])]
            if not cuts:
                break
            split = cuts[-1]
            lines.append(line[:split])
            line = "    " + line[split + 1:]
        lines.append(line)
    return "\n".join(lines) + "\n"


def render():
    headers = list(entries())
    for kind in ("Challenge", "Solution"):
        units = ["PairwiseBlob"]
        if kind == "Challenge":
            units = ["PairwiseBlob." + name for name in
                     ("SelectionDefs", "GenericDefs", "JoinedDefs", "ExampleDefs", "OrderDefs", "SlideDefs")]
        body = "module\n\n" + "".join(f"public import {unit}\n" for unit in units)
        body += ("\n@[expose] public section\n\nnamespace PairwiseBlobChallenge\n"
                 "open PairwiseBlob\n"
                 "open scoped Classical\n\n")
        for name, signature, args, source in headers:
            prefix = next((scope for scope in ("Network", "Example")
                           if source.startswith(scope + ".")), None)
            if prefix:
                body += "open PairwiseBlob.Network Finset" + (" PairwiseBlob.Example" if prefix == "Example" else "") + " in\n"
            body += statement(name, signature)
            term = f"exact PairwiseBlob.{source} {args}".rstrip()
            body += "  " + (term if kind == "Solution" else "sorry") + "\n\n"
        yield OUT / (kind + ".lean"), body + "end PairwiseBlobChallenge\n"
    config = {
        "challenge_module": "PairwiseBlob.Challenge",
        "solution_module": "PairwiseBlob.Solution",
        "theorem_names": ["PairwiseBlobChallenge." + name for name, _, _, _ in headers],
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
