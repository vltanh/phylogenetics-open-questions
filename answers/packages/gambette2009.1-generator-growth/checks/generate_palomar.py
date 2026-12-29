"""Derive matching Challenge and Solution exports from the proof modules."""

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "lean"
LIB = ROOT / "GeneratorGrowth"
OUT = ROOT / "palomar" / "GeneratorGrowth"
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
        rest = rest[i + 1 :].lstrip()
    assert rest.startswith(":"), signature
    return " ".join(explicit)


def entries():
    for row in json.loads(TABLE.read_text()):
        text = (LIB / (row["module"] + ".lean")).read_text()
        src = row["source"]
        signatures = re.finditer(r"^theorem ([.\w]+)\b", text, re.MULTILINE | re.DOTALL)

        def qualified(match, text=text):
            stack = []
            for verb, part in re.findall(
                r"^(namespace|end) ([.\w]+)", text[: match.start()], re.MULTILINE
            ):
                if verb == "namespace":
                    stack.append(part)
                elif stack and stack[-1] == part:
                    stack.pop()
            return ".".join([x for v in stack for x in v.split(".")][1:] + [match[1]])

        (stmt,) = [m for m in signatures if src == qualified(m)]
        sig = re.split(r" :=(?: by\b|\n)", text[stmt.end() :], maxsplit=1)[0]
        assert "\ntheorem " not in sig, src
        signature = " ".join(filter(None, (row["binders"], sig.strip())))
        signature = signature.replace("2*π", "2 * Real.pi")
        args = arguments(signature)
        if src in {
            "typed_count", "port_bound", "source_count_by_vertices", "burnside", "signed_count",
            "ordered_count", "ordered_labelling_bound", "source_class_le_ordered",
        }:
            args = "(V := V) " + args
        yield row["target"], signature, args, src


def statement(name, signature):
    lines = []
    for line in f"theorem {name} {signature} := by".splitlines():
        while len(line) > 106:
            cuts = [
                m.start() for m in re.finditer(r"(?<=[}\])]) (?=[({\[])", line[:108])
            ]
            if not cuts:
                break
            split = cuts[-1]
            lines.append(line[:split])
            line = "    " + line[split + 1 :]
        lines.append(line)
    return "\n".join(lines) + "\n"


def render():
    headers = list(entries())
    for kind in ("Challenge", "Solution"):
        units = ["GeneratorGrowth"]
        if kind == "Challenge":
            units = [
                "GeneratorGrowth." + name
                for name in ("Defs", "BridgeDefs")
            ]
        body = "module\n\n" + "".join(f"public import {unit}\n" for unit in units)
        body += (
            "\n@[expose] public section\n\nnamespace GeneratorGrowthChallenge\n"
            "open GeneratorGrowth Finset Filter Topology\nopen Real (log)\nattribute [local instance] Classical.propDecidable\n"
            "\n"
        )
        for name, signature, args, source in headers:
            use_ports = name in {"assignment_realization", "assignment_count", "weighted_assignments"}
            if use_ports:
                body += "section\nvariable {Vertex : Type*}\n\n"
            body += statement(name, signature)
            term = f"exact GeneratorGrowth.{source} {args}".rstrip()
            body += "  " + (term if kind == "Solution" else "sorry") + "\n\n"
            if use_ports:
                body += "end\n\n"
        yield OUT / (kind + ".lean"), body + "end GeneratorGrowthChallenge\n"
    config = {
        "challenge_module": "GeneratorGrowth.Challenge",
        "solution_module": "GeneratorGrowth.Solution",
        "theorem_names": ["GeneratorGrowthChallenge." + name for name, _, _, _ in headers],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    yield OUT / "comparator.json", json.dumps(config, indent=2) + "\n"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    options = parser.parse_args()
    for path, data in render():
        if options.check:
            assert path.read_text() == data, path
        else:
            path.write_text(data)
    print("The theorem exports match the library.")
