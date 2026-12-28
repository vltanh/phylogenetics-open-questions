"""Render the independent interfaces or check signatures and audited declarations."""

from pathlib import Path
import argparse
import json
import re

root = Path(__file__).resolve().parents[1]
proof = root / "OrderedDisplays"
palomar = root / "palomar/OrderedDisplays"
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


contexts = {
    "": "",
    "labels": "{L : Type} [DecidableEq L]",
    "L": "{L : Type}",
    "tree": "{L : Type} {t : Hierarchy L}",
    "chain": "{H K X : Type} [Fintype H] [Fintype K]\n    (P : Chain H) (Q : Chain K)",
    "site": "{X : Type} [Fintype X]",
    "tripods": "(A B : Tripod)",
    "graphs": "{X : Type} {G F : Graph X}",
    "net": "{X V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]",
    "column": "{X V W : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]",
    "markers": "{X V W : Type} [Fintype X] [DecidableEq X]\n    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]"
}

namespaces = {
    "Transfer": "Chain.",
    "ThreeSites": "Quartet.Tripod.",
    "Quartets": "Quartet.Tripod.",
    "Registry": "Network.",
    "NetworkRecovery": "Network.Net.",
    "Decode": "Network.Net.",
    "Marker": "Network.Net.",
    "Triangle": "Network.Triangle."
}


def signature(mod, name, context):
    source = (proof / (mod + ".lean")).read_text()
    found = re.search(r"^theorem " + re.escape(name) + r"\b([\s\S]*?) :=(?: by)?\n", source, re.M)
    if not found:
        raise ValueError(name)
    sig = found[1]
    if context:
        sig = " " + contexts[context] + "\n    " + sig.lstrip()
    return sig


def output(path, text):
    if verify:
        if path.read_text() != text:
            raise SystemExit(f"Out of sync {path}")
    else:
        path.write_text(text)


for role in ["Challenge", "Solution"]:
    imports = "OrderedDisplays.Model" if role == "Challenge" else "OrderedDisplays"
    body = f"module\n\npublic import {imports}\n\n@[expose] public section\n\n"
    body += "open OrderedDisplays OrderedDisplays.Quartet OrderedDisplays.Network\n"
    body += "open OrderedDisplays.Network.Triangle\n\nnamespace OrderedDisplaysChallenge\n\n"
    for module, name, source, context in targets:
        v = signature(module, name, context)
        body += f"theorem {name}{v} := by\n"
        if role == "Challenge":
            body += "  sorry\n\n"
        else:
            body += f"  exact OrderedDisplays.{namespaces.get(module, '')}{name} {args(v)}".rstrip() + "\n\n"
    body += "end OrderedDisplaysChallenge\n"
    output(palomar / (role + ".lean"), body)

names = ["OrderedDisplaysChallenge." + name for _, name, _, _ in targets]
if len(set(names)) != len(names):
    raise SystemExit("Duplicate target")
comparator = {
    "challenge_module": "OrderedDisplays.Challenge",
    "solution_module": "OrderedDisplays.Solution",
    "theorem_names": names,
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}
output(palomar / "comparator.json", json.dumps(comparator, indent=2) + "\n")

output(palomar / "target_modules.json",
       json.dumps({name: "Solution" for _, name, _, _ in targets}, indent=2) + "\n")

audit = (root / "scripts/Audit.lean").read_text()
modules = {"OrderedDisplays." + p.stem for p in proof.glob("*.lean")}
modules.update(["OrderedDisplays", "OrderedDisplays.Solution"])
if set(re.findall(r"^import all ([\w.]+)$", audit, re.MULTILINE)) != modules:
    raise SystemExit("Audit imports differ from the library and Solution modules.")
for field, expected in (("included", sorted(modules)), ("required", names)):
    row = next(line for line in audit.splitlines() if line.startswith(f"  let {field} :"))
    observed = re.findall(r"`([\w.]+)", row)
    if (sorted(observed) if field == "included" else observed) != expected:
        raise SystemExit(f"Audit declaration list differs from {field}.")
base = {"Defs", "Process", "NetworkModel", "QuartetModel", "TriangleModel", "MutationModel", "Model"}
for file in base:
    source = (proof / (file + ".lean")).read_text()
    if re.search(r"^(?:lemma|theorem) |\b(?:sorry|admit|axiom|native_decide)\b", source, re.M):
        raise SystemExit(f"Non-definition in {file}.")
    for module in re.findall(r"^(?:public )?import (OrderedDisplays\.[\w.]+)", source, re.M):
        if module not in {"OrderedDisplays." + name for name in base}:
            raise SystemExit(f"Proof import {module} in {file}.")
print("Signatures, target order and audit imports agree.")
