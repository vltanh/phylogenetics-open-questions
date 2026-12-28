"""Render the independent interfaces or check signatures and audited declarations."""

from pathlib import Path
import argparse
import json
import re

root = Path(__file__).resolve().parents[1]
proof = root / "AggregateSplits"
palomar = root / "palomar/AggregateSplits"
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
    found = re.search(r"^theorem " + re.escape(name) + r"\b([\s\S]*?) :=(?: by)?\n", source, re.M)
    if not found:
        raise ValueError(name)
    return re.sub(r"\(_(ht) :", r"(\1 :", found[1])


def output(path, text):
    if verify:
        if path.read_text() != text:
            raise SystemExit(f"Out of sync {path}")
    else:
        path.write_text(text)


for role in ["Challenge", "Solution"]:
    imports = "AggregateSplits.ChallengeDefs" if role == "Challenge" else "AggregateSplits"
    body = f"module\n\npublic import {imports}\n\n@[expose] public section\n\n"
    body += ("open MeasureTheory ProbabilityTheory Finset Filter\n"
             "open scoped BigOperators Classical ENNReal NNReal Topology\n"
             "open AggregateSplits\n\nnamespace AggregateSplitsTarget\n\n"
             "variable {E : Type*} [Fintype E] [DecidableEq E]\n\n")
    for module, name, source, context in targets:
        v = signature(module, name)
        body += f"theorem {name}{v} := by\n"
        if role == "Challenge":
            body += "  sorry\n\n"
        else:
            body += f"  exact AggregateSplits.{context}{name} {args(v)}".rstrip() + "\n\n"
    body += "end AggregateSplitsTarget\n"
    output(palomar / (role + ".lean"), body)

names = ["AggregateSplitsTarget." + name for _, name, _, _ in targets]
if len(set(names)) != len(names):
    raise SystemExit("Duplicate target")
comparator = {
    "challenge_module": "AggregateSplits.Challenge",
    "solution_module": "AggregateSplits.Solution",
    "theorem_names": names,
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}
output(palomar / "comparator.json", json.dumps(comparator, indent=2) + "\n")

output(palomar / "target_modules.json",
       json.dumps({name: "Solution" for _, name, _, _ in targets}, indent=2) + "\n")

audit = (root / "scripts/Audit.lean").read_text()
modules = {"AggregateSplits." + p.stem for p in proof.glob("*.lean")}
modules.update(["AggregateSplits", "AggregateSplits.Solution", "AggregateSplits.ChallengeDefs"])
if set(re.findall(r"^import all ([\w.]+)$", audit, re.MULTILINE)) != modules:
    raise SystemExit("Audit imports differ from the library and Solution modules.")
for field, expected in (("included", sorted(modules)), ("required", names)):
    row = next(line for line in audit.splitlines() if line.startswith(f"  let {field} :"))
    observed = re.findall(r"`([\w.]+)", row)
    if (sorted(observed) if field == "included" else observed) != expected:
        raise SystemExit(f"Audit declaration list differs from {field}.")
base = {"Core", "CircleDefs", "SiteDefs", "ProjectionDefs", "Statements"}
for file in base:
    source = (proof / (file + ".lean")).read_text()
    if re.search(r"^(?:lemma|theorem) |\b(?:sorry|admit|axiom|native_decide)\b", source, re.M):
        raise SystemExit(f"Non-definition in {file}.")
    for module in re.findall(r"^(?:public )?import (AggregateSplits\.[\w.]+)", source, re.M):
        if module not in {"AggregateSplits." + name for name in base}:
            raise SystemExit(f"Proof import {module} in {file}.")
if (palomar / "ChallengeDefs.lean").read_text() != "module\n\npublic import AggregateSplits.Statements\n":
    raise SystemExit("Challenge must import only the definition modules.")
print("Signatures, target order and audit imports agree.")
