"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "TripletMax"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "lca_nontrivial_ne_leaf": ("TreeBridge", "lca_nontrivial_ne_leaf", ""),
    "lca_trichotomy": ("TreeBridge", "lca_trichotomy", ""),
    "depth_count": ("Costs", "depth_count", "{A : Clade} {t : Tree}"),
    "separated_iff": ("Costs", "separated_iff", "{A B : Clade} {t : Tree}"),
    "reconciliation_identity": ("Costs", "reconciliation_identity", ""),
    "rf_family": ("Minus", "rf_family", ""),
    "dup_eq_mismatch": ("TreeBridge", "dup_eq_mismatch", ""),
    "tinyRF_eq": ("TreeBridge", "tinyRF_eq", ""),
    "rf_eq_twice_dup": ("TreeBridge", "rf_eq_twice_dup", ""),
    "pruned_triplet": ("Triples", "pruned_triplet", ""),
    "local_table": ("Triples", "local_table", ""),
    "complement_length": ("Main", "complement_length", ""),
    "complement_usedTaxa": ("Main", "complement_usedTaxa", ""),
    "complement_taxa_predicate": ("Main", "complement_taxa_predicate", ""),
    "common_taxon_preserved": ("Main", "common_taxon_preserved", ""),
    "complement_block_count": ("Main", "complement_block_count", ""),
    "complement_dup_score": ("Main", "complement_dup_score", ""),
    "complement_rf_score": ("Main", "complement_rf_score", ""),
    "genes_union": ("Minus", "genes_union", ""),
    "direct_dup": ("Minus", "direct_dup", ""),
    "minus_score": ("Minus", "minus_score", ""),
    "dup_decision_reduction": ("Main", "dup_decision_reduction", ""),
    "rf_decision_reduction": ("Main", "rf_decision_reduction", ""),
    "restricted_dup_decision_reduction": ("Main", "restricted_dup_decision_reduction", ""),
    "restricted_rf_decision_reduction": ("Main", "restricted_rf_decision_reduction", ""),
    "minus_decision": ("Minus", "minus_decision", ""),
    "dup_order_iff": ("Main", "dup_order_iff", ""),
    "exact_dup_gap": ("Main", "exact_dup_gap", ""),
    "combined_score": ("Main", "combined_score", ""),
    "combined_order_iff": ("Main", "combined_order_iff", ""),
    "mixed_minus": ("Minus", "mixed_minus", ""),
    "l_reduction_bounds_general": ("Main", "l_reduction_bounds_general", ""),
    "approximation_transfer_general": ("Main", "approximation_transfer_general", ""),
    "l_reduction_bounds": ("Main", "l_reduction_bounds", ""),
    "approximation_transfer": ("Main", "approximation_transfer", ""),
    "minus_scaled": ("Minus", "minus_scaled", ""),
    "minus_gap": ("Minus", "minus_gap", ""),
    "affine_error": ("Minus", "affine_error", ""),
    "cut_identity": ("CutPrice", "cut_identity", "{t : Tree} {E : Edges}"),
    "input_union": ("Cuts", "input_union", "{V : Clade} {E : Edges}"),
    "cut_threshold": ("Cuts", "cut_threshold", "{V : Clade} {E : Edges}"),
    "complete_coal": ("Fill", "complete_coal", "{t g : Tree} {X : Clade}"),
    "branch_bound": ("Branches", "branch_bound", "{t : Tree} {X : Clade} {e : ℕ × ℕ} {z : ℕ}"),
    "branch_equal": ("Branches", "branch_equal", "{t : Tree} {X : Clade} {e : ℕ × ℕ} {z : ℕ}"),
    "pair_bound": ("Branches", "pair_bound", "{t : Tree} {X : Clade}"),
    "pair_equal": ("Branches", "pair_equal", "{t : Tree} {X : Clade}"),
    "duplicate_combs": ("Comb", "duplicate_combs", ""),
    "complete_dup_decision": ("DupFull", "complete_dup_decision", ""),
    "depth_order": ("Order", "depth_order", "{t : Tree}"),
    "optimal_comb": ("Comb", "optimal_comb", "{t : Tree}"),
    "order_exists": ("Order", "order_exists", "{X : Clade} {L : List ℕ}"),
    "anchored_half": ("Common", "anchored_half", ""),
    "require_order": ("Guard", "require_order", "{t : Tree} {V : Clade} {z : ℕ} {E : Edges} {x y : ℕ}"),
    "fixed_profile": ("Guard", "fixed_profile", "{t : Tree} {V : Clade} {z : ℕ} {E : Edges} {L : List ℕ} {x y : ℕ}"),
    "guarded_combs": ("Comb", "guarded_combs", "{V : Clade} {z : ℕ} {E : Edges} {x y : ℕ}"),
    "complete_decision": ("Guard", "complete_decision", ""),
    "comb_decision": ("Comb", "comb_decision", ""),
    "full_rf_price": ("Clades", "full_rf_price", ""),
    "path_partition": ("Paths", "path_partition", "{w : Price} {H : Finset Clade}"),
    "clear_count": ("Sparse", "clear_count", "{w : Price} {H : Finset Clade} {A B : Clade}"),
    "state_bound": ("Sparse", "state_bound", ""),
    "costs_exact": ("Sparse", "costs_exact", "{w : Price} {H : Finset Clade}"),
    "table_realized": ("Optimal", "table_realized", "{w f : Price} {H V : Finset Clade} {X : Clade}"),
    "split_states": ("Optimal", "split_states", "{w : Price} {H : Finset Clade} {A B C : Clade}"),
    "anchor_every": ("Optimal", "anchor_every", "{w f : Price} {H : Finset Clade} {X : Clade}"),
    "sparse_minimum": ("Optimal", "sparse_minimum", "{w : Price} {H : Finset Clade}"),
    "maxrf_exact": ("Optimal", "maxrf_exact", ""),
    "maxrf_threshold": ("Optimal", "maxrf_threshold", ""),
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
    imports = ["SparseDefs", "CombDefs"] if challenge else ["Optimal", "Common"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open TripletMax",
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
