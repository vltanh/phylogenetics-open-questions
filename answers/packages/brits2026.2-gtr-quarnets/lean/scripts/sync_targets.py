"""Render the independent interfaces or check signatures and audited declarations."""

from pathlib import Path
import argparse
import json
import re

root = Path(__file__).resolve().parents[1]
proof = root / "GTRQuarnets"
palomar = root / "palomar/GTRQuarnets"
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
    "d": "{d : ℕ}",
    "basis": "{X : Type} [Fintype X] {d : ℕ}\n    {pi : X → ℝ} {phi : Mode d → X → ℝ}",
    "paths": "{X Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}\n    {pi : X → ℝ} {phi : Mode d → X → ℝ}",
    "kernel": "{X : Type} {d : ℕ}",
    "state": "{X : Type} [Fintype X] {d : ℕ}",
    "cut": "{d : ℕ} {L R : Trinet d} {b : Spectrum d}",
    "observed": "{X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}\n    {pi : X → ℝ} {phi : Mode d → X → ℝ}",
    "single": "{X Y Ω I : Type} [Fintype X] [Fintype Ω] {d : ℕ}",
    "global": "{X Y Ω I J : Type} [Fintype X] [Fintype Ω] {d : ℕ}"
}


def signature(mod, name, context):
    source = (proof / (mod + ".lean")).read_text()
    found = re.search(r"^theorem " + re.escape(name) + r"\b([\s\S]*?) :=(?: by)?\n", source, re.M)
    if not found:
        raise ValueError(name)
    sig = found[1]
    if mod == "Collision":
        sig = sig.replace("theta pi", "F81.theta pi").replace("triangle pi", "F81.triangle pi")
    return (" " + contexts[context] + "\n   " if context else "") + sig


def output(path, text):
    if verify:
        if path.read_text() != text:
            raise SystemExit(f"Out of sync {path}")
    else:
        path.write_text(text)


for role in ["Challenge", "Solution"]:
    imports = "GTRQuarnets.Model" if role == "Challenge" else "GTRQuarnets"
    body = f"module\n\npublic import {imports}\n\n@[expose] public section\n\n"
    body += "open GTRQuarnets\n\nnamespace GTRQuarnetsChallenge\n\n"
    for module, name, source, context in targets:
        v = signature(module, name, context)
        body += f"theorem {name}{v} := by\n"
        if role == "Challenge":
            body += "  sorry\n\n"
        else:
            body += f"  exact GTRQuarnets.{name} {args(v)}".rstrip() + "\n\n"
    body += "end GTRQuarnetsChallenge\n"
    output(palomar / (role + ".lean"), body)

names = ["GTRQuarnetsChallenge." + name for _, name, _, _ in targets]
if len(set(names)) != len(names):
    raise SystemExit("Duplicate target")
comparator = {
    "challenge_module": "GTRQuarnets.Challenge",
    "solution_module": "GTRQuarnets.Solution",
    "theorem_names": names,
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}
output(palomar / "comparator.json", json.dumps(comparator, indent=2) + "\n")

output(palomar / "target_modules.json",
       json.dumps({name: "Solution" for _, name, _, _ in targets}, indent=2) + "\n")

audit = (root / "scripts/Audit.lean").read_text()
modules = {"GTRQuarnets." + p.stem for p in proof.glob("*.lean")}
modules.update(["GTRQuarnets", "GTRQuarnets.Solution"])
if set(re.findall(r"^import all ([\w.]+)$", audit, re.MULTILINE)) != modules:
    raise SystemExit("Audit imports differ from the library and Solution modules.")
for field, expected in (("included", sorted(modules)), ("required", names)):
    row = next(line for line in audit.splitlines() if line.startswith(f"  let {field} :"))
    observed = re.findall(r"`([\w.]+)", row)
    if (sorted(observed) if field == "included" else observed) != expected:
        raise SystemExit(f"Audit declaration list differs from {field}.")
for file in ("Defs", "Profiles", "Model"):
    source = (proof / (file + ".lean")).read_text()
    if re.search(r"^(?:lemma|theorem) |\b(?:sorry|admit|axiom|native_decide)\b", source, re.M):
        raise SystemExit(f"Non-definition in {file}.")
    for module in re.findall(r"^(?:public )?import (GTRQuarnets\.[\w.]+)", source, re.M):
        if module not in {"GTRQuarnets.Defs", "GTRQuarnets.Profiles"}:
            raise SystemExit(f"Proof import {module} in {file}.")
print("Signatures, target order and audit imports agree.")
