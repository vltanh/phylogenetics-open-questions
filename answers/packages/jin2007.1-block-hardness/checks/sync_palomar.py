"""Render the independent interfaces or check signatures and audited declarations."""

from pathlib import Path
import argparse
import json
import re

root = Path(__file__).resolve().parents[1] / "lean"
proof = root / "FixedTreeParsimony"
palomar = root / "palomar/FixedTreeParsimony"
targets = json.loads((root / "scripts/targets.json").read_text())
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
verify = parser.parse_args().check


def args(signature):
    remaining = signature.lstrip()
    fields = []
    while remaining and remaining[0] in '({[':
        depth = 0
        for i, char in enumerate(remaining):
            if char in '({[':
                depth += 1
            elif char in ')}]':
                depth -= 1
                if depth == 0:
                    break
        if remaining[0] == '(':
            fields.extend(remaining[1:i].split(':')[0].split())
        remaining = remaining[i + 1:].lstrip()
    if not remaining.startswith(':'):
        raise ValueError(remaining)
    return ' '.join(fields)


def signature(mod, name):
    source = (proof / (mod + ".lean")).read_text()
    found = re.search(r"^theorem " + re.escape(name) + r"\b([\s\S]*?) := by\n", source, re.M)
    if not found:
        raise ValueError(name)
    return found[1]


def output(path, text):
    if verify:
        if path.read_text() != text:
            raise SystemExit(f"Out of sync {path}")
    else:
        path.write_text(text)


for role in ["Challenge", "Solution"]:
    imports = ("FixedTreeParsimony.Tables"
               if role == "Challenge" else "FixedTreeParsimony")
    body = f"module\n\npublic import {imports}\n\nset_option autoImplicit false\n\n@[expose] public section\n\n"
    body += "namespace FixedTreeParsimonyChallenge\n\nopen FixedTreeParsimony\nopen Finset\nopen scoped BigOperators Classical\n\n"
    for module, name, source in targets:
        v = re.sub(r"(?<!\.)\b(Tree|Alignment|Edge|Profile|Site|Edges)\b",
                   r"FixedTreeParsimony.\1", signature(module, name))
        body += f"theorem {name}{v} := by\n"
        if role == "Challenge":
            body += "  sorry\n\n"
        else:
            body += f"  exact FixedTreeParsimony.{name} {args(v)}".rstrip() + "\n\n"
    body += "end FixedTreeParsimonyChallenge\n"
    output(palomar / (role + ".lean"), body)

names = ["FixedTreeParsimonyChallenge." + name for _, name, _ in targets]
if len(set(names)) != len(names):
    raise SystemExit("Duplicate target")
comparator = {
    "challenge_module": "FixedTreeParsimony.Challenge",
    "solution_module": "FixedTreeParsimony.Solution",
    "theorem_names": names,
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}
output(palomar / "comparator.json", json.dumps(comparator, indent=2) + "\n")

audit = (root / "scripts/Audit.lean").read_text()
modules = {"FixedTreeParsimony." + p.stem for p in proof.glob("*.lean")}
modules.update(["FixedTreeParsimony", "FixedTreeParsimony.Solution"])
imports = "".join(f"import all {module}\n" for module in sorted(modules))
routes = [(name, label) for _, name, label in targets]
routes.extend(json.loads((root / "scripts/routes.json").read_text()))
if len(set(name for name, _ in routes)) != len(routes):
    raise SystemExit("Duplicate proof route")
results = ",\n   ".join(f'("{label}", \x60\x60FixedTreeParsimony.{name})' for name, label in routes)
audit = re.sub(r"(?:^import all [\w.]+\n)+", imports, audit, flags=re.M)
audit = re.sub(r"  \[\(\"[\s\S]*?\)\]", f"  [{results}]", audit, count=1)
for field, expected in (("included", sorted(modules)), ("required", names)):
    row = ", ".join("\x60" + n for n in expected)
    audit = re.sub(rf"^  let {field} :.*$", f"  let {field} : List Name := [{row}]", audit, flags=re.M)
output(root / "scripts/Audit.lean", audit)
if set(re.findall(r"^import all ([\w.]+)$", audit, re.MULTILINE)) != modules:
    raise SystemExit("Audit imports differ from the library and Solution modules.")
for field, expected in (("included", sorted(modules)), ("required", names)):
    row = next(line for line in audit.splitlines() if line.startswith(f"  let {field} :"))
    observed = re.findall(r"`([\w.]+)", row)
    if (sorted(observed) if field == "included" else observed) != expected:
        raise SystemExit(f"Audit declaration list differs from {field}.")
declarations = set()
for path in [proof / "Main.lean"]:
    for name in re.findall(r"^theorem (\w+)", path.read_text(), re.MULTILINE):
        declarations.add((path.stem, name))
if declarations != {(module, name) for module, name, _ in targets}:
    raise SystemExit("Every public result in Main must occur in the comparison.")
print("Signatures, target order and audit imports agree.")
