"""Render the independent interfaces or check signatures and audited declarations."""

from pathlib import Path
import argparse
import json
import re

root = Path(__file__).resolve().parents[1] / "lean"
proof = root / "StarStickiness"
palomar = root / "palomar/StarStickiness"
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
    found = re.search(r"^theorem Proofs\." + re.escape(name) + r"\b([\s\S]*?) :=", source, re.M)
    if not found:
        raise ValueError(name)
    return found[1]


def output(path, text):
    if verify:
        if path.read_text() != text:
            raise SystemExit(f"Out of sync {path}")
    else:
        path.write_text(text)


base = ("\nnamespace StarStickinessDraft\n\nopen Finset Filter MeasureTheory ProbabilityTheory\n"
        "open scoped BigOperators Topology Classical\n\n")
model = (proof / "Model.lean").read_text()
header, shared = model.split("-- BEGIN SHARED DEFINITIONS\n")
shared, tail = shared.split("-- END SHARED DEFINITIONS\n")
assert not tail.strip()
intro = """/-!
# Tropical Fréchet means on phylogenetic trees

Pair coordinates are taken modulo addition of a constant. Radius is the maximum
minus the minimum. Loss is squared radius of a difference and samples use sums.
The four-point condition is membership in a finite union of cones. Elementary
tangents test derivatives and ties on a cone. Feasible stationary contact
systems give all minimum radii and describe the entire sample mean set.
For a fixed tree, persistence tests compare population minima across cones
and examine directional scores whose expectation vanishes. Eventual empirical
uniqueness allows an atom at the tree. Strict scores yield perturbation
budgets and a global margin at a unique mean. Radial lower bounds give a
variance inequality and finite sampling estimates at a prescribed radius.
On the full four-point space, a pendant shift moves a mean by any prescribed
distance. A sufficiently distant contaminant of any positive mass can force
the whole mean set outside any given ball.
For clock trees, active cuts and balanced allocations test optimality.
Implications detect ties and zero scores. Label invariance forces the star
with sharp ambient and rooted constants attained by finite orbits.
-/
"""
challenge = header + intro + shared + "@[expose] public section\n" + base
solution = ("module\n\npublic import StarStickiness\n\nset_option autoImplicit false\n\n"
            "@[expose] public section\n" + base)
check = "module\n\nimport StarStickiness.Solution\n\nset_option autoImplicit false\n" + base


def context(module, name):
    if module in {"TreeFan", "Directions", "FanRay", "Cone", "FanTies",
                  "FanExistence", "Stations", "FanMoment", "ConeLaw", "ConeEssential",
                  "FanMean", "FanUnique", "Growth", "Persistence", "Admixture", "Tangent",
                  "Radial", "Risk", "Rate", "Variance", "ExclusionTests", "Neighbourhood"}:
        ctx = ("{E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] "
               "[Fintype X] [DecidableEq X] [MeasurableSpace Ω]")
        if name in {"tests_finite", "candidates_finite"}:
            ctx = ctx.replace(" [Nonempty E]", "")
        if name == "sampling_bound":
            ctx = ctx.replace(" [Fintype E] [Nonempty E]", "")
        return ctx
    x = "{X : Type*} [Fintype X] [DecidableEq X]"
    ix = "{I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]"
    e = "{E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]"
    if module in {"Projection", "Flow", "Margins", "Modulus", "Tight"}:
        ix = ix.replace("{I X", "{I E X")
    if module in {"LawCandidate", "Essential"}:
        x = x.replace("{X", "{E X")
    if module == "Modulus":
        x = x.replace("{X", "{I E X")
    if name == "eventual_empirical_star":
        x = x.replace("{X", "{I X")
    if module == "Projection":
        return ix + " [Nonempty I]"
    if name == "active_iff_ray":
        return "{I E X : Type*} [DecidableEq X]"
    if name == "competitor_test":
        return "{I X : Type*} [Fintype X] [DecidableEq X] (z : LeafPair X → ℝ)"
    if name == "ray_loss":
        return "{E X I : Type*} [DecidableEq E] [Fintype I] [Fintype E] [Nonempty E]"
    if name == "ray_distance":
        return "{E : Type*} [DecidableEq E] [Fintype E] [Nonempty E]"
    if module in {"Derivative", "Law"}:
        return e
    if name == "ambient_star_cut_criterion":
        return "{I E : Type*} [Fintype I] [Fintype E] [Nonempty E] [DecidableEq E]"
    if name == "tight_cut":
        return "{I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]"
    if module == "StrongLaw":
        return "{Ω E X : Type*} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]"
    if module == "Stickiness":
        return "{X Ω : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace Ω]"
    if name in {"active_zero", "eventual_empirical_star", "law_modulus"}:
        return x
    if module in {"Extremal", "Population", "Exchangeable", "Essential", "LawCandidate"}:
        return x
    return ix


sections = {}
for module, name, _ in targets:
    v = signature(module, name).replace("_hu :", "hu :")
    explicit = ("z " if name == "competitor_test" else "") + args(v)
    sections.setdefault(context(module, name), []).append((name, v, explicit))
for variables, results in sections.items():
    section = "section\nvariable " + variables + "\n"
    challenge += section
    solution += section
    check += section
    for name, v, explicit in results:
        statement = f"theorem {name}{v} := by"
        challenge += statement + " sorry\n\n"
        solution += statement + f"\n  exact Proofs.{name} {explicit}".rstrip() + "\n\n"
        check += f"example{v} := by\n  exact StarStickinessDraft.{name} {explicit}".rstrip() + "\n\n"
    challenge += "end\n"
    solution += "end\n"
    check += "end\n"
output(palomar / "Challenge.lean", challenge + "\nend StarStickinessDraft\n")
output(palomar / "Solution.lean", solution + "\nend StarStickinessDraft\n")
output(root / "scripts/Check.lean", check + "\nend StarStickinessDraft\n")

names = ["StarStickinessDraft." + name for _, name, _ in targets]
if len(set(names)) != len(names):
    raise SystemExit("Duplicate target")
comparator = {
    "challenge_module": "StarStickiness.Challenge",
    "solution_module": "StarStickiness.Solution",
    "theorem_names": names,
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}
output(palomar / "comparator.json", json.dumps(comparator, indent=2) + "\n")

audit = (root / "scripts/Audit.lean").read_text()
modules = {"StarStickiness." + p.stem for p in proof.glob("*.lean")}
modules.update(["StarStickiness", "StarStickiness.Solution"])
imports = "".join(f"import all {module}\n" for module in sorted(modules))
routes = [(name, label) for _, name, label in targets]
routes.extend(("Proofs." + name, label) for _, name, label in targets)
routes.extend(json.loads((root / "scripts/routes.json").read_text()))
if len(set(name for name, _ in routes)) != len(routes):
    raise SystemExit("Duplicate proof route")
results = ",\n   ".join(f'("{label}", \x60\x60StarStickinessDraft.{name})' for name, label in routes)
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
