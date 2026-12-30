"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "OPR"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "fitch_attached_lower": ("Semantic", "fitch_attached_lower", ""),
    "fitch_attached_attains": ("Semantic", "fitch_attached_attains", ""),
    "fitch_isLeast": ("Semantic", "fitch_isLeast", ""),
    "unrooted_fitch_isLeast": ("Semantic", "unrooted_fitch_isLeast", ""),
    "ancestral_semantics": ("Claims", "ancestral_semantics", "{α : Type}"),
    "binary_profile_budget_iff": ("Radius", "binary_profile_budget_iff", "{α : Type}"),
    "clause_feasibility": ("Claims", "clause_feasibility", "{α : Type}"),
    "valid_shape_classification": ("Structural", "valid_shape_classification", "{α : Type}"),
    "tree_refines": ("Structural", "tree_refines", "{α : Type}"),
    "all_refinements": ("Structural", "all_refinements", "{α : Type}"),
    "refinement_coverage": ("Claims", "refinement_coverage", "{α : Type}"),
    "resolution_leaves": ("Stability", "resolution_leaves", "{α : Type}"),
    "degree_four_count": ("Bounds", "degree_four_count", "{α : Type}"),
    "input_certificate": ("Claims", "input_certificate", "{α : Type}"),
    "baseCost_formula": ("Bounds", "baseCost_formula", "{α : Type}"),
    "comb_fitch": ("Reduction", "comb_fitch", "{α : Type}"),
    "tree_fitch_score": ("Reduction", "tree_fitch_score", "{α : Type}"),
    "exact_score": ("Claims", "exact_score", "{α : Type}"),
    "sparse_balanced_data": ("Claims", "sparse_balanced_data", "{α : Type}"),
    "completion_score_le": ("Budget", "completion_score_le", "{α : Type}"),
    "full_reduction": ("Claims", "full_reduction", "{α : Type}"),
    "satisfiable_iff_OPR": ("Main", "satisfiable_iff_OPR", "{α : Type}"),
    "cut_balance": ("Cut", "cut_balance", "{α : Type} [DecidableEq α]"),
    "edge_count": ("Cut", "edge_count", "{α : Type} [DecidableEq α]"),
    "edge_size": ("Cut", "edge_size", "{α : Type} [DecidableEq α]"),
    "cut_base": ("Cut", "cut_base", "{α : Type} [DecidableEq α]"),
    "cut_sparse": ("Cut", "cut_sparse", "{α : Type} [DecidableEq α]"),
    "distinct_characters": ("Distinct", "distinct_characters", "{α : Type} [DecidableEq α]"),
    "column_errors": ("Distinct", "column_errors", "{α : Type} [DecidableEq α]"),
    "distinct_taxa": ("Distinct", "distinct_taxa", "{α : Type} [DecidableEq α]"),
    "cut_reduction": ("Cut", "cut_reduction", "{α : Type} [DecidableEq α]"),
    "passive_resolve": ("Radius", "passive_resolve", "{α : Type}"),
    "site_agree_active": ("Radius", "site_agree_active", "{α : Type}"),
    "active_distance_bound": ("Radius", "active_distance_bound", "{α : Type}"),
    "local_influence": ("Claims", "local_influence", "{α : Type}"),
    "row_decomposition": ("Radius", "row_decomposition", "{α : Type}"),
    "optimizeRows_correct": ("Radius", "optimizeRows_correct", "{α : Type}"),
    "unary_decomposition": ("Claims", "unary_decomposition", "{α : Type}"),
    "radius_three_algorithm": ("Claims", "radius_three_algorithm", "{α : Type}"),
    "conditioned_score": ("Condition", "conditioned_score", "{α : Type} [DecidableEq α]"),
    "conditioned_best": ("Condition", "conditioned_best", "{α : Type} [DecidableEq α]"),
    "search_le": ("Condition", "search_le", "{α : Type} [DecidableEq α]"),
    "cover_optimizer": ("Condition", "cover_optimizer", "{α : Type} [DecidableEq α]"),
    "cover_decision": ("Condition", "cover_decision", "{α : Type} [DecidableEq α]"),
    "score_lipschitz": ("Stability", "score_lipschitz", "{α : Type}"),
    "one_site_bounds": ("Stability", "one_site_bounds", "{α : Type}"),
    "aggregate_bounds": ("Stability", "aggregate_bounds", "{α : Type}"),
    "aggregate_radius": ("Stability", "aggregate_radius", "{α : Type}"),
    "ratio_bound": ("Stability", "ratio_bound", "{α : Type}"),
    "total_tolerance": ("Condition", "total_tolerance", "{α : Type}"),
    "all_cover": ("Condition", "all_cover", "{α : Type} [DecidableEq α]"),
    "approximation": ("Condition", "approximation", "{α : Type} [DecidableEq α]"),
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
                assert imp.startswith(("Mathlib.", "Lean.", "Init.")) or imp.endswith("Defs"), imp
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
    imports = ["ConditionDefs"] if challenge else ["Condition"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open OPR",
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
