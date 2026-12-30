"""Render the independent interfaces or check signatures and audited declarations."""

from pathlib import Path
import argparse
import json
import re

root = Path(__file__).resolve().parents[1] / "lean"
proof = root / "WickedForests"
palomar = root / "palomar/WickedForests"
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


def signature(module, name):
    source = read(module)
    local = name.split('.')[-1]
    target = local if module == "Finite" else "Proofs." + local
    hit = re.search(r"^theorem " + re.escape(target) + r"\b([\s\S]*?) :=", source, re.M)
    if not hit:
        raise ValueError(name)
    return hit[1]


def proof_name(name):
    parts = name.split(".")
    return ".".join(parts[:-1] + ["Proofs", parts[-1]])


def read(module):
    return (proof / (module + ".lean")).read_text()


def block(module, start, end):
    text = read(module)
    left = text.index(start)
    right = text.index(end, left + len(start))
    return text[left:right].strip()


def output(path, text):
    if verify:
        if path.read_text() != text:
            raise SystemExit(f"Out of sync {path}")
    else:
        path.write_text(text)


# Challenge uses the same definitions and imports as the proof library.
def shared():
    model = read("Defs")
    header, body = model.split("@[expose] public section", 1)
    text = "@[expose] public section" + body.rsplit("end WickedForests", 1)[0]
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    text = re.sub(r"\n\s*\n", "\n", text)
    text = re.sub(r",\n      (?=\(\d+,\d+,\d+\))", ", ", text)
    return header + text.strip() + "\n"


# Keep the compiled enumeration independent of Mathlib's native objects.
def replay():
    pieces = [
        ("/-- A species tree shape", "abbrev EdgeList"),
        ("def pairs", "/-- Interleave"),
        ("def fact", "/-- Clear the finite-edge"),
        ("/-- With smaller children first", "/-- The ith column"),
        ("def permuteMask", "def canonical"),
        ("def profiles", "def matching"),
        ("def shapeList", "def upperRows"),
        ("def lowest", "/-- Bits are visited"),
        ("/-- Singleton images", "def pullback"),
        ("/-- An entry associates", "def testMixture"),
    ]
    data = "\n\n".join(block("Defs", start, end) for start, end in pieces)
    path = root / "scripts/FullEight.lean"
    before, tail = path.read_text().split("namespace FullEight.Data\n", 1)
    _, after = tail.split("end FullEight.Data", 1)
    output(path, before + "namespace FullEight.Data\n\n" + data +
           "\n\nend FullEight.Data" + after)


replay()

base = """
open Finset Filter Real Grid
open scoped Topology
"""
challenge = shared() + base
solution = ("module\n\npublic import WickedForests\n\nset_option autoImplicit false\n\n"
            "@[expose] public section\nnamespace WickedForests\n" + base)
check = ("module\n\nimport WickedForests.Solution\n\nset_option autoImplicit false\n\n"
         "namespace WickedForests\n" + base)
for module, name, _ in targets:
    scope, _, local = name.rpartition('.')
    context = ("namespace " + scope + "\n" if scope else "")
    end = "end " + scope + "\n" if scope else ""
    if scope == "Anchors":
        context += "open Alignment\n"
    if scope == "Grid":
        context += "variable {σ : Type} [Fintype σ] [DecidableEq σ]\n"
    if local == "mixture_exclusion":
        context += "section\nvariable {I : Type} [Fintype I]\n"
        end = "end\n"
    v = signature(module, name)
    explicit = args(v)
    statement = f"theorem {local}{v} := by"
    challenge += context + statement + " sorry\n" + end
    solution += "\n" + context + statement + f"\n  exact Proofs.{local} {explicit}".rstrip() + "\n" + end
    check += "\n" + context + f"example{v} := by\n  exact {local} {explicit}".rstrip() + "\n" + end
finish = "end WickedForests\n"
output(palomar / "Challenge.lean", challenge + finish)
output(palomar / "Solution.lean", solution + finish)
output(root / "scripts/Check.lean", check + finish)

names = ["WickedForests." + name for _, name, _ in targets]
if len(set(names)) != len(names):
    raise SystemExit("Duplicate target")
comparator = {
    "challenge_module": "WickedForests.Challenge",
    "solution_module": "WickedForests.Solution",
    "theorem_names": names,
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}
output(palomar / "comparator.json", json.dumps(comparator, indent=2) + "\n")

audit = (root / "scripts/Audit.lean").read_text()
modules = {"WickedForests." + p.stem for p in proof.glob("*.lean")}
modules.update(["WickedForests", "WickedForests.Solution"])
imports = "".join(f"import all {module}\n" for module in sorted(modules))
routes = [(name, label) for _, name, label in targets]
routes.extend((proof_name(name), label) for _, name, label in targets)
routes.extend(json.loads((root / "scripts/routes.json").read_text()))
if len(set(name for name, _ in routes)) != len(routes):
    raise SystemExit("Duplicate proof route")
results = ",\n   ".join(f'("{label}", \x60\x60WickedForests.{name})' for name, label in routes)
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
print("Signatures, target order and audit imports agree.")
