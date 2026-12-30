"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "SprtaAugmentation"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "network_acyclic": ("Network", "network_acyclic", "{A E : Type*}"),
    "network_arities": ("Arity", "network_arities", "{A E : Type*}"),
    "network_size": ("Arity", "network_size", "{A E : Type*}"),
    "merge_chain": ("Display", "merge_chain", "{A E : Type*} (on : E → Bool)"),
    "routing_rule": ("Display", "routing_rule", "{A E : Type*} (on : E → Bool)"),
    "compatible_display": ("Display", "compatible_display", "{A E : Type*} [DecidableEq E] (on : E → Bool)"),
    "backbone_display": ("Display", "backbone_display", "{A E : Type*} [DecidableEq E]"),
    "single_display": ("Display", "single_display", "{A E : Type*} [DecidableEq E]"),
    "independent_moves": ("Blocks", "independent_moves", "(on : ℕ → Bool)"),
    "interaction_criterion": ("Main", "interaction_criterion", "{V : Type*} {E : Type*} (base : V → V → Prop) (chosen : E → Prop) (tail head : E → V)"),
    "port_reduction": ("Main", "port_reduction", "{I : Type*} {m : ℕ} (source target : Fin m → I) (chosen : Fin m → Prop)"),
    "weighted_threshold_reduction": ("Main", "weighted_threshold_reduction", "{I : Type*} {m : ℕ} (source target : Fin m → I)"),
    "free_pendant_ports_acyclic": ("Main", "free_pendant_ports_acyclic", "{I : Type*} {m : ℕ} (source target : Fin m → I) (chosen : Fin m → Prop)"),
    "sink_rule": ("Retain", "sink_rule", "{E : Type*} {R : E → E → Prop} [DecidableEq E]"),
    "table_exact": ("Retain", "table_exact", "{E : Type*} {R : E → E → Prop} [DecidableEq E]"),
    "mass_step": ("Retain", "mass_step", "{E : Type*} [DecidableEq E]"),
    "best_exists": ("Retain", "best_exists", "{E : Type*}"),
    "component_cycles": ("Retain", "component_cycles", "{E : Type*} {R : E → E → Prop} [DecidableEq E] {C : Finset (Finset E)}"),
    "optimum_union": ("Retain", "optimum_union", "{E : Type*} {R : E → E → Prop} [DecidableEq E] {C : Finset (Finset E)}"),
    "optimal_retention": ("Retain", "optimal_retention", "{E : Type*} [DecidableEq E] {C : Finset (Finset E)}"),
}

CONFIG = {
    "challenge_module": LIBRARY + ".Challenge",
    "solution_module": LIBRARY + ".Solution",
    "theorem_names": [NAMESPACE + "." + n for n in TARGETS],
    "definition_names": [],
    "enable_nanoda": True,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}


def arguments(body):
    """Read positional arguments from the result's outer binders."""
    s = body.strip()
    names = []
    while s[0] in "({[":
        closing = {"(": ")", "{": "}", "[": "]"}[s[0]]
        depth = 1
        for end in range(1, len(s)):
            depth += (s[end] == s[0]) - (s[end] == closing)
            if not depth:
                break
        if s[0] == "(":
            names.extend(s[1:end].split(":")[0].split())
        s = s[end+1:].strip()
    assert s.startswith(":"), s
    return " ".join(names)


def read_targets():
    """Take each signature from its labelled declaration."""
    files = sorted((ROOT / LIBRARY).glob("*.lean"))
    sources = {p.stem: p.read_text() for p in files}
    for module, source in sources.items():
        assert not re.search(r"^\s*(axiom|constant)\b|\b(sorry|admit|native_decide)\b", source, re.M)
        if module.endswith("Defs"):
            assert not re.search(r"\b(?:theorem|lemma)\b", source)
            for imp in re.findall(r"^(?:public )?import (\S+)", source, re.M):
                assert imp.startswith(("Mathlib.", "Lean.")) or imp.endswith("Defs"), imp
    heads = {}
    for key, (module, reference, section) in TARGETS.items():
        name = reference.rsplit(".", 1)[1] if "." in reference else reference
        pattern = (r"^/-- [\x60]([\w:]+)[\x60] [^\n]*? -/\ntheorem " +
                   re.escape(name) + r"\b([\s\S]*?)(?: := by| :=| where)\n")
        ((label, body),) = re.findall(pattern, sources[module], re.M)
        assert "\ntheorem " not in body, name
        if section:
            body = " " + section + "\n    " + body.strip()
        heads[key] = (label, body)
    return files, heads


def wrappers(heads, challenge):
    imports = ["NetworkDefs", "RetainDefs", "BlocksDefs"] if challenge else ["Network", "Arity", "Blocks", "Retain"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open SprtaAugmentation",
            "open Finset", "open scoped Classical", ""]
    for name, (_, body) in heads.items():
        _, reference, _ = TARGETS[name]
        proof = "sorry" if challenge else f"exact {LIBRARY}.{reference} {arguments(body)}".rstrip()
        theorem = "theorem " + name + body + " := by\n  " + proof
        out.extend([theorem, ""])
    return "\n".join(out) + "\nend " + NAMESPACE + "\n"


def audit(files):
    text = (ROOT / "scripts" / "Audit.template.txt").read_text()
    imports = ["import all " + LIBRARY + "." + p.stem for p in files]
    imports.append("import all " + CONFIG["solution_module"])
    text = text.replace("__IMPORTS__", "\n".join(imports))
    text = text.replace("__PAPER_RESULTS__", "  [" + ",\n   ".join(
        '("' + n + '", ' + chr(96)*2 + LIBRARY + "." + ref + ")"
        for n, (_, ref, _) in TARGETS.items()) + "]")
    text = text.replace("__SOLUTION_RESULTS__", "  [" + ",\n   ".join(
        chr(96)*2 + n for n in CONFIG["theorem_names"]) + "]")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    opts = parser.parse_args()
    files, heads = read_targets()
    for path, content in {
        PAL / "Challenge.lean": wrappers(heads, True),
        PAL / "Solution.lean": wrappers(heads, False),
        PAL / "comparator.json": json.dumps(CONFIG, indent=2) + "\n",
        ROOT / "scripts" / "Audit.lean": audit(files),
    }.items():
        if opts.check:
            assert path.read_text() == content, path
        else:
            path.write_text(content)


if __name__ == "__main__":
    main()
