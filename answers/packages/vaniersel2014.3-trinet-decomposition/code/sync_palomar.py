"""Write or check the generated Lean Comparator sources and the axiom audit."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1] / "lean"
NAMESPACE = "TrinetDecomposition"
MODULES = ("Closure", "Restriction", "Trace")
TARGETS = {
    "saturation_least_closed", "pair_closures_enumerate", "nested_path_hull",
    "shortest_trace_recovers", "trim_longest_genuine_suffix",
}

signatures = []
for module in MODULES:
    source = (LEAN / NAMESPACE / f"{module}.lean").read_text()
    signatures.extend(signature for signature in re.findall(r"^theorem ([\s\S]+?) := by\n", source, re.MULTILINE)
                      if signature.split()[0] in TARGETS)
assert {signature.split()[0] for signature in signatures} == TARGETS
names = [f"{NAMESPACE}.{signature.split()[0]}" for signature in signatures]
assert len(set(names)) == len(names)
assert all("theorem " not in signature for signature in signatures)

header = (f"module\n\npublic import {NAMESPACE}.Model\n\n@[expose] public section\n\n"
          f"namespace {NAMESPACE}\n\nopen Finset List Relation\n\nvariable {{L : Type}} [DecidableEq L] {{V Shape : Type}}\n\n")
stubs = [f"theorem {signature} := by\n  sorry" for signature in signatures]
solution = "module\n\n" + "".join(f"public import {NAMESPACE}.{module}\n" for module in MODULES)
config = {
    "challenge_module": f"{NAMESPACE}.Challenge",
    "solution_module": f"{NAMESPACE}.Solution",
    "theorem_names": names,
    "definition_names": [],
    "enable_nanoda": True,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}
audit = f"import {NAMESPACE}.Solution\n\n" + "".join(f"#print axioms {name}\n" for name in names)

parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
palomar = LEAN / "palomar" / NAMESPACE
for path, contents in {
    palomar / "Challenge.lean": header + "\n\n".join(stubs) + f"\n\nend {NAMESPACE}\n",
    palomar / "Solution.lean": solution,
    palomar / "comparator.json": json.dumps(config, indent=2) + "\n",
    LEAN / "scripts/Audit.lean": audit,
}.items():
    if args.write:
        path.parent.mkdir(exist_ok=True)
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path.relative_to(LEAN)}")
print("Comparator sources and axiom audit match the proved interfaces")
