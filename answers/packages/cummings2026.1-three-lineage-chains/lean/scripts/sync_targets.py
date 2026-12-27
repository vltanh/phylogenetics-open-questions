"""Render the independent interfaces or check signatures and audited declarations."""

from pathlib import Path
import argparse
import json
import re

root = Path(__file__).resolve().parents[1]
proof = root / "TwoCycleChains"
palomar = root / "palomar/TwoCycleChains"
targets = json.loads((root / "scripts/targets.json").read_text())
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
verify = parser.parse_args().check

def args(signature):
    s=signature.lstrip()
    fields=[]
    while s and s[0] in '({[':
        depth=0
        for i,c in enumerate(s):
            if c in '({[': depth+=1
            elif c in ')}]':
                depth-=1
                if depth==0: break
        if s[0]=='(':
            fields.extend(s[1:i].split(':')[0].split())
        s=s[i+1:].lstrip()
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
    imports = ("TwoCycleChains.MimicDefs\npublic import TwoCycleChains.ContextDefs"
               if role == "Challenge" else "TwoCycleChains")
    body = f"module\n\npublic import {imports}\n\n@[expose] public section\n\n"
    body += "namespace TwoCycleChainsChallenge\nopen TwoCycleChains\nopen scoped BigOperators Topology\n\n"
    for module, name, source in targets:
        v = signature(module, name)
        body += f"theorem {name}{v} := by\n"
        if role == "Challenge":
            body += "  sorry\n\n"
        else:
            body += f"  exact TwoCycleChains.{name} {args(v)}".rstrip() + "\n\n"
    body += "end TwoCycleChainsChallenge\n"
    output(palomar / (role + ".lean"), body)

names = ["TwoCycleChainsChallenge." + name for _, name, _ in targets]
if len(set(names)) != len(names):
    raise SystemExit("Duplicate target")
comparator = {
    "challenge_module": "TwoCycleChains.Challenge",
    "solution_module": "TwoCycleChains.Solution",
    "theorem_names": names,
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}
output(palomar / "comparator.json", json.dumps(comparator, indent=2) + "\n")

audit = (root / "scripts/Audit.lean").read_text()
modules = {"TwoCycleChains." + p.stem for p in proof.glob("*.lean")}
modules.update(["TwoCycleChains", "TwoCycleChains.Solution"])
if set(re.findall(r"^import all ([\w.]+)$", audit, re.MULTILINE)) != modules:
    raise SystemExit("Audit imports differ from the library and Solution modules.")
for field, expected in (("included", sorted(modules)), ("required", names)):
    row = next(line for line in audit.splitlines() if line.startswith(f"  let {field} :"))
    observed = re.findall(r"`([\w.]+)", row)
    if (sorted(observed) if field == "included" else observed) != expected:
        raise SystemExit(f"Audit declaration list differs from {field}.")
print("Signatures, target order and audit imports agree.")
