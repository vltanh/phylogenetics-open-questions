"""Render the independent interfaces or check signatures and audited declarations."""

from pathlib import Path
import argparse
import json
import re

root = Path(__file__).resolve().parents[1] / "lean"
proof = root / "EdgeMuConsensus"
palomar = root / "palomar/EdgeMuConsensus"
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
    return found[1].replace("(_hSide :", "(hSide :")


def output(path, text):
    if verify:
        if path.read_text() != text:
            raise SystemExit(f"Out of sync {path}")
    else:
        path.write_text(text)


for role in ("Main", "Challenge", "Solution"):
    modules = {
        "Main": ["EdgeMuConsensus.Conditional", "EdgeMuConsensus.Paths", "EdgeMuConsensus.TableBound"],
        "Challenge": ["EdgeMuConsensus.PathDefs"],
        "Solution": ["EdgeMuConsensus"],
    }[role]
    body = "module\n\n" + "".join(f"public import {m}\n" for m in modules)
    body += "\nset_option autoImplicit false\n\n@[expose] public section\n\n"
    ns = "EdgeMuConsensus" if role == "Main" else "EdgeMuConsensusDraft"
    body += f"namespace {ns}\n"
    if role == "Main":
        body += "open EdgeMuConsensusDraft\n"
    body += "open Finset\nopen scoped Classical\n\n"
    for module, name, label, ref in targets:
        v = signature(module, name)
        body += f"theorem {name}{v} := by\n"
        if role == "Challenge":
            body += "  sorry\n\n"
        else:
            prefix = "EdgeMuConsensusProof" if role == "Main" else "EdgeMuConsensus"
            body += f"  exact {prefix}.{name} {args(v)}".rstrip() + "\n\n"
    body += f"end {ns}\n"
    output((proof if role == "Main" else palomar) / (role + ".lean"), body)

names = ["EdgeMuConsensusDraft." + name for _, name, _, _ in targets]
if len(set(names)) != len(names):
    raise SystemExit("Duplicate target")
comparator = {
    "challenge_module": "EdgeMuConsensus.Challenge",
    "solution_module": "EdgeMuConsensus.Solution",
    "theorem_names": names,
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}
output(palomar / "comparator.json", json.dumps(comparator, indent=2) + "\n")

audit = (root / "scripts/Audit.lean").read_text()
modules = {"EdgeMuConsensus." + p.stem for p in proof.glob("*.lean")}
modules.update(["EdgeMuConsensus", "EdgeMuConsensus.Solution"])
if set(re.findall(r"^import all ([\w.]+)$", audit, re.MULTILINE)) != modules:
    raise SystemExit("Audit imports differ from the library and Solution modules.")
for field, expected in (("included", sorted(modules)), ("required", names)):
    row = next(line for line in audit.splitlines() if line.startswith(f"  let {field} :"))
    observed = re.findall(r"`([\w.]+)", row)
    if (sorted(observed) if field == "included" else observed) != expected:
        raise SystemExit(f"Audit declaration list differs from {field}.")
if re.findall(r'\("([:\w]+)", ``EdgeMuConsensusProof\.(\w+)\)', audit) != [
        (label, name) for _, name, label, _ in targets]:
    raise SystemExit("Paper dependencies differ from the target list.")
print("Signatures, target order and audit imports agree.")
