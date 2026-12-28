"""Render the independent interfaces or check signatures and audited declarations."""

from pathlib import Path
import argparse
import json
import re

root = Path(__file__).resolve().parents[1]
proof = root / "TemporalRefinement"
palomar = root / "palomar/TemporalRefinement"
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


def signature(mod, name, context):
    source = (proof / (mod + ".lean")).read_text()
    if context + name not in source:
        context = ""
    found = re.search(r"^theorem " + re.escape(context + name) + r"\b([\s\S]*?) :=(?: by)?\n", source, re.M)
    if not found:
        raise ValueError(name)
    front = re.sub(r"/--[\s\S]*?-/", "", source[:found.start()]).rstrip()
    variables = re.findall(r"^variable [^\n]+(?:\n    \{[^\n]*)*$", front, re.M)
    omit = re.search(r"^omit [^\n]+ in$", front.splitlines()[-1])
    headers = "\n".join(variables) + "\n\n" + (omit[0] + "\n" if omit else "")
    suffix = found[1]
    if name in {"sparse","clean","shortfall"}:
        suffix = " (h : Supports m P G p)" + suffix
        headers = headers.replace("variable (h : Supports m P G p)\n","")
    return headers, suffix


def output(path, text):
    if verify:
        if path.read_text() != text:
            raise SystemExit(f"Out of sync {path}")
    else:
        path.write_text(text)


for role in ["Challenge", "Solution"]:
    imports = "TemporalRefinement.Tape" if role == "Challenge" else "TemporalRefinement"
    body = f"module\n\npublic import {imports}\n\n@[expose] public section\n\n"
    body += ("open Finset TemporalRefinement\n"
             "open scoped BigOperators Classical\n\n"
             "namespace TemporalRefinementChallenge\n\n")
    for module, name, source, context in targets:
        headers, v = signature(module, name, context)
        body += "section\n\n" + headers
        body += f"theorem {name}{v} := by\n"
        if role == "Challenge":
            body += "  sorry\n\n"
        else:
            body += f"  exact TemporalRefinement.{context}{name} {args(v)}".rstrip() + "\n\n"
        body += "end\n\n"
    body += "end TemporalRefinementChallenge\n"
    output(palomar / (role + ".lean"), body)

names = ["TemporalRefinementChallenge." + name for _, name, _, _ in targets]
if len(set(names)) != len(names):
    raise SystemExit("Duplicate target")
comparator = {
    "challenge_module": "TemporalRefinement.Challenge",
    "solution_module": "TemporalRefinement.Solution",
    "theorem_names": names,
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "external_kernels": {"nanoda": ["nanoda_bin"], "con-ron": ["con-ron", "--verified", "--jobs=1"]},
}
output(palomar / "comparator.json", json.dumps(comparator, indent=2) + "\n")

output(palomar / "target_modules.json",
       json.dumps({name: "Solution" for _, name, _, _ in targets}, indent=2) + "\n")

audit = (root / "scripts/Audit.lean").read_text()
modules = {"TemporalRefinement." + p.stem for p in proof.glob("*.lean")}
modules.update(["TemporalRefinement", "TemporalRefinement.Solution"])
if set(re.findall(r"^import all ([\w.]+)$", audit, re.MULTILINE)) != modules:
    raise SystemExit("Audit imports differ from the library and Solution modules.")
for field, expected in (("included", sorted(modules)), ("required", names)):
    row = next(line for line in audit.splitlines() if line.startswith(f"  let {field} :"))
    observed = re.findall(r"`([\w.]+)", row)
    if (sorted(observed) if field == "included" else observed) != expected:
        raise SystemExit(f"Audit declaration list differs from {field}.")
base = {"Defs", "Statements", "Lanes", "Donors", "Observed", "Algorithm", "Tape"}
for file in base:
    source = (proof / (file + ".lean")).read_text()
    if re.search(r"^(?:lemma|theorem) |\b(?:sorry|admit|axiom|native_decide)\b", source, re.M):
        raise SystemExit(f"Non-definition in {file}.")
    for module in re.findall(r"^(?:public )?import (TemporalRefinement\.[\w.]+)", source, re.M):
        if module not in {"TemporalRefinement." + name for name in base}:
            raise SystemExit(f"Proof import {module} in {file}.")
print("Signatures, target order and audit imports agree.")
