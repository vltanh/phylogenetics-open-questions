"""Derive matching Challenge and Solution exports from the proof modules."""

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "lean"
LIB = ROOT / "CommonLevelOne"
OUT = ROOT / "palomar" / "CommonLevelOne"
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
        for ns, words in {
            "Tree": "gall switched Iso Clade frameFork frameSet",
            "Network": "node Mark",
            "Equation": "compare",
            "Expr": "Active",
            "CommonLevelOne": "Tree",
        }.items():
            for word in words.split():
                sig = re.sub(rf"(?<![\w.]){word}\b", f"{ns}.{word}", sig)
        signature = " ".join(filter(None, (row["binders"], sig.strip())))
        yield row["target"], signature, arguments(signature), src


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
        units = ["CommonLevelOne"]
        if kind == "Challenge":
            units = [
                "CommonLevelOne." + name
                for name in ('ClusterDefs', 'ComponentDefs', 'Defs', 'FaceDefs', 'GallDefs')
            ]
        body = "module\n\n" + "".join(f"public import {unit}\n" for unit in units)
        body += (
            "\n@[expose] public section\n\nnamespace CommonLevelOneChallenge\n"
            "open CommonLevelOne\n"
            "\n"
        )
        for name, signature, args, source in headers:
            body += statement(name, signature)
            term = f"exact CommonLevelOne.{source} {args}".rstrip()
            body += "  " + (term if kind == "Solution" else "sorry") + "\n\n"
        yield OUT / (kind + ".lean"), body + "end CommonLevelOneChallenge\n"
    config = {
        "challenge_module": "CommonLevelOne.Challenge",
        "solution_module": "CommonLevelOne.Solution",
        "theorem_names": ["CommonLevelOneChallenge." + name for name, _, _, _ in headers],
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
