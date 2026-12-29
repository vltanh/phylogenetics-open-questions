"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "GhostTransfer"
directory = root / "palomar" / library
namespace = library + "Challenge"
targets = {
    "vertical_leaf": "I u",
    "gene_edge_dated": "I hr hp",
    "contemporary": "I N μ γ L ok r h",
    "leaf_safe": "I N μ leaves vertical cross",
    "fork_standard": "I hs",
    "fork_count": "I",
    "fork_exact_support": "I",
    "fork_incomparable": "I safe h",
    "fork_dated": "I safe",
    "fork_construction": "I hs safe",
    "possible_iff": "I hs",
    "core_exists": "I",
    "support": "A u s",
    "diverse_kept": "A d hu",
    "sketch_exists": "I hs",
    "regular": "A hs",
    "rank_bound": "A",
    "ancestral": "A d h",
    "exact_support": "A d",
    "separate": "A h",
    "across": "A d a h",
    "dated": "A d a",
    "simple_extension": "I hs h d",
    "two_species": "N ok m b",
    "need_diversity": "I h",
    "simple_iff": "I hs",
    "observed_safe": "I H",
    "observed_diverse": "I H",
    "observed_simple": "I H",
    "cut_bound": "N ok s T disj sub",
    "force_sources": "d ok faith w",
    "lower_bound": "d ok faith T R w big",
    "sharp_lower": "I d h N μ ok faith",
    "optimal": "I hs h d sat",
    "grid_sharp": "z h",
    "reticulation_exact": "I",
    "hybrid_bound": "I",
    "network_valid": "I H",
    "graph_reticulation_exact": "I",
    "internal_path": "I u v h",
    "tip_reachable_support": "I u s h",
    "original_to_place": "I v",
    "vertical_ancestry": "I h",
    "ghost_support": "I u s",
    "speciation_reconciliation": "I H hu",
    "transfer_incomparable": "I H v",
    "arc_dated": "I a",
    "event_inside": "I hv hs",
    "transfer_landing_overlap": "I v",
    "reconciliation_valid": "I H",
    "universal_extension": "I H"
}
files = sorted((root / library).glob("*.lean"))
heads = {}
references = {}
domain = " {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]"
instance = domain + "\n    (I : Input V S)"
sketch = domain + "\n    {I : Input V S} (A : Sketch I)"
host = " {W S : Type} [Fintype W] [Fintype S]"
witness = (" {V S W : Type} [Fintype V] [DecidableEq V] [Fintype S] [Fintype W]\n"
           "    {I : Input V S} {N : Host W S} {μ : V → Locus W}")
for p in files:
    source = p.read_text()
    pattern = r"^/-- `(.+?)` [^\n]+ -/\ntheorem ([\w.]+)([\s\S]*?) (?:where|:=|:= by)\n"
    for label, name, body in re.findall(pattern, source, re.M):
        ident = name
        context = ""
        if p.stem.startswith("Fork"):
            ident = "fork_" + name
            context = "Forks."
            body = re.sub(r"\b(net|image|arrival) I", r"Forks.\1 I", body)
        elif name in {"support", "diverse_kept"}:
            context = "Core."
        elif name in {"regular", "rank_bound", "across",
                      "ancestral", "exact_support", "separate", "dated"}:
            context = "Sketch."
        elif name in {"two_species", "cut_bound"}:
            context = "Host."
        binders = {
            "Host.": host,
            "Core.": sketch.replace("Sketch I", "Core I"),
            "Sketch.": sketch,
        }.get(context, instance)
        if p.stem == "Witness":
            binders = witness
        if name == "grid_sharp":
            binders = ""
        assert ident not in heads
        heads[ident] = "theorem " + ident + binders + body + " := by\n  "
        references[ident] = library + "." + context + name
assert heads.keys() == targets.keys()
for p in files + [root / (library + ".lean")]:
    assert not re.search(r"\b(sorry|admit|axiom|constant|native_decide)\b", p.read_text()), p
definitions = {"GridData", "ForkData"}
seen = set()
while definitions - seen:
    stem = next(iter(definitions - seen))
    seen.add(stem)
    text = (root / library / (stem + ".lean")).read_text()
    assert not re.search(r"^/-- `", text, re.M)
    for n in re.findall(r"^(?:public )?import (\S+)", text, re.M):
        if n.startswith(library + "."):
            definitions.add(n.split(".")[-1])
        else:
            assert n.startswith("Mathlib."), n
config = {
    "challenge_module": library + ".Challenge",
    "solution_module": library + ".Solution",
    "theorem_names": [namespace + "." + n for n in targets],
    "definition_names": [],
    "enable_nanoda": True,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}
audit = (root / "scripts" / "Audit.template.txt").read_text()
imports = ["import all " + library + "." + p.stem for p in files]
imports.append("import all " + library)
imports.append("import all " + config["solution_module"])
audit = audit.replace("__IMPORTS__", "\n".join(imports))
audit = audit.replace("__PAPER_RESULTS__", "  [" + ",\n   ".join(
    '("' + n + '", ``' + references[n] + ")" for n in targets) + "]")
audit = audit.replace("__SOLUTION_RESULTS__", "  [" + ",\n   ".join(
    "``" + n for n in config["theorem_names"]) + "]")


def wrappers(challenge):
    imports = "public import GhostTransfer.ForkData\npublic import GhostTransfer.GridData" if challenge else "public import GhostTransfer"
    header = f"""module

{imports}

set_option autoImplicit false

@[expose] public section
"""
    header += f"""
namespace {namespace}
open GhostTransfer Finset
open scoped Classical
"""
    body = []
    for n, args in targets.items():
        proof = "sorry" if challenge else f"exact {references[n]} {args}".rstrip()
        body.append(heads[n] + proof)
    return header + "\n" + "\n\n".join(body) + "\n\nend " + namespace + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    opts = parser.parse_args()
    for path, content in {
        directory / "Challenge.lean": wrappers(True),
        directory / "Solution.lean": wrappers(False),
        directory / "comparator.json": json.dumps(config, indent=2) + "\n",
        root / "scripts" / "Audit.lean": audit,
    }.items():
        if opts.check:
            assert path.read_text() == content, path
        else:
            path.write_text(content)


if __name__ == "__main__":
    main()
