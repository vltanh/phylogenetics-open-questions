"""Generate the independent statements and the corresponding proof terms."""
from pathlib import Path
import argparse
import json
import re

LEAN = Path(__file__).resolve().parents[1] / "lean"
ROOT = LEAN.parent
DEST = LEAN / "palomar" / "NeighborConditioning"
LIBRARY = "NeighborConditioning"
CHALLENGE = "NeighborConditioningChallenge"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
SCOPES = "open scoped BigOperators Matrix.Norms.L2Operator\nopen Matrix\n"
VARIABLES = "variable {I J : Type*} [Fintype I] [Fintype J]\n"

TARGETS = [(entry["module"], entry["source"].split(".")[-1], entry["args"], entry["paper"])
           for entry in json.loads((ROOT / "checks/target-map.json").read_text())]


def without_comments(text):
    """Mask nested Lean comments, preserving strings and line positions."""
    out = list(text)
    i, depth, string = 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                out[i:i+2] = "  "
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                out[i:i+2] = "  "
                depth -= 1
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif string:
            if text[i] == "\\":
                i += 2
            elif text[i] == '"':
                string = False
                i += 1
            else:
                i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out[i:end] = " " * (end-i)
            i = end
        elif text.startswith("/-", i):
            depth = 1
            out[i:i+2] = "  "
            i += 2
        elif text[i] == '"':
            string = True
            i += 1
        else:
            i += 1
    if depth or string:
        raise ValueError("Unterminated comment or string in source")
    return "".join(out)


DECL = re.compile(
    r"(?m)^(?:(?:private|protected|noncomputable)\s+)?"
    r"(?:@\[[^\n]*\]\s+)?(?P<kind>abbrev|def|theorem|lemma)\s+"
    r"(?P<name>[A-Za-z0-9_]+)\b"
)


def declarations(module):
    text = without_comments((LEAN / LIBRARY / f"{module}.lean").read_text())
    starts = list(DECL.finditer(text))
    result = {}
    for number, match in enumerate(starts):
        end = starts[number+1].start() if number+1 < len(starts) else len(text)
        block = text[match.start():end]
        scope = re.search(r"(?m)^(?:namespace|end|variable|open|noncomputable section)\b", block)
        if scope:
            block = block[:scope.start()]
        block = "\n".join(line.rstrip() for line in block.strip().splitlines())
        if ":=" not in block:
            raise ValueError(f"No body delimiter in {module}.{match['name']}")
        header = block.split(":=", 1)[0].rstrip()
        result[match["name"]] = {"kind": match["kind"], "text": block, "header": header}
    return result


def qualified(module, name, namespace=CHALLENGE):
    return f"{namespace}.{'Certificates.' if module in ('Certificates', 'Blocks') else ''}{name}"


def canonical_data():
    modules = {name: declarations(name) for name in ("Core", "Spectral", "Certificates", "Blocks")}
    definitions = []
    for module, declarations_ in modules.items():
        for name, decl in declarations_.items():
            if decl["kind"] in ("def", "abbrev"):
                definitions.append((module, name, decl["text"]))
    assert len({qualified(m, n) for m, n, _, _ in TARGETS}) == len(TARGETS)
    return modules, definitions


def definition_block(definitions):
    out = [f"namespace {CHALLENGE}", ""]
    for module, _, text in definitions:
        if module not in ("Certificates", "Blocks"):
            out.extend([text, ""])
    out.extend(["namespace Certificates", "", VARIABLES.rstrip(), ""])
    for module, _, text in definitions:
        if module in ("Certificates", "Blocks"):
            out.extend([text, ""])
    out.extend(["end Certificates", f"end {CHALLENGE}", ""])
    return "\n".join(out)


def interface(modules, definitions, solution):
    dependency = f"{LIBRARY}.Main" if solution else "Mathlib"
    out = [f"module\npublic import {dependency}\n",
           "@[expose] public noncomputable section", SCOPES.rstrip(), "", definition_block(definitions),
           f"namespace {CHALLENGE}", ""]
    nested = False
    for module, name, args, locator in TARGETS:
        if module in ("Certificates", "Blocks") and not nested:
            out.extend(["namespace Certificates", "", VARIABLES.rstrip(), ""])
            nested = True
        header = modules[module][name]["header"].replace("(_hs :", "(hs :")
        assert header.startswith(f"theorem {name} "), f"Unexpected target header {name}"
        out.append(header + " := by")
        if solution:
            out.append(f"  exact {qualified(module, name, LIBRARY)} {args}")
        else:
            out.append("  sorry")
        out.append("")
    if nested:
        out.extend(["end Certificates", ""])
    out.extend([f"end {CHALLENGE}", ""])
    return "\n".join(out)


def generated():
    modules, definitions = canonical_data()
    for name in ("Challenge", "Solution"):
        yield DEST / (name + ".lean"), interface(modules, definitions, name == "Solution")
    cfg = dict(challenge_module=LIBRARY + ".Challenge", solution_module=LIBRARY + ".Solution",
               theorem_names=[qualified(m, n) for m, n, _, _ in TARGETS],
               definition_names=[], permitted_axioms=AXIOMS, enable_nanoda=True)
    yield DEST / "comparator.json", json.dumps(cfg, indent=2) + "\n"


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    for path, source in generated():
        if parser.parse_args().check:
            assert path.read_text() == source, path
        else:
            path.write_text(source)
