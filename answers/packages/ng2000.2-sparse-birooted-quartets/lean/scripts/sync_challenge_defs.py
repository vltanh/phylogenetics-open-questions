"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "SparseBirooted"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "mem_erase": ("Trees", "mem_erase", "{α β : Type}"),
    "clade_erase": ("Trees", "clade_erase", "{α β : Type}"),
    "unique_erase": ("Trees", "unique_erase", "{α β : Type}"),
    "displays_erase": ("Trees", "displays_erase", "{α β : Type}"),
    "displays_map_inl": ("Trees", "displays_map_inl", "{α β : Type}"),
    "tag_equivalence": ("Expansion", "tag_equivalence", "{α β : Type}"),
    "tag_active": ("Expansion", "tag_active", "{α β : Type}"),
    "prune_mem": ("Prune", "prune_mem", "{α : Type} [DecidableEq α]"),
    "prune_clade": ("Prune", "prune_clade", "{α : Type} [DecidableEq α]"),
    "prune_unique": ("Prune", "prune_unique", "{α : Type} [DecidableEq α]"),
    "prune_display": ("Prune", "prune_display", "{α : Type} [DecidableEq α]"),
    "graft_mem": ("Prune", "graft_mem", "{α : Type} [DecidableEq α]"),
    "graft_unique": ("Prune", "graft_unique", "{α : Type} [DecidableEq α]"),
    "graft_display": ("Prune", "graft_display", "{α : Type} [DecidableEq α]"),
    "graft_pair": ("Prune", "graft_pair", "{α : Type} [DecidableEq α]"),
    "private_quartet": ("Prune", "private_quartet", "{α : Type} [DecidableEq α]"),
    "unused_taxon": ("Prune", "unused_taxon", "{α : Type} [DecidableEq α]"),
    "ignore_unused": ("Kernel", "ignore_unused", "{α : Type} [DecidableEq α]"),
    "total_incidence": ("Incidence", "total_incidence", "{α : Type} [DecidableEq α]"),
    "cover_incidence": ("Incidence", "cover_incidence", "{α : Type} [DecidableEq α]"),
    "ordinary_excess": ("Incidence", "ordinary_excess", "{α : Type} [DecidableEq α]"),
    "frequency_identity": ("Incidence", "frequency_identity", "{α : Type} [DecidableEq α]"),
    "joint_bound": ("Incidence", "joint_bound", "{α : Type} [DecidableEq α]"),
    "dropped_private": ("Kernel", "dropped_private", "{α : Type} [DecidableEq α]"),
    "core_records": ("Kernel", "core_records", "{α : Type} [DecidableEq α]"),
    "core_listed": ("Kernel", "core_listed", "{α : Type} [DecidableEq α]"),
    "kernel_iff": ("Kernel", "kernel_iff", "{α : Type} [DecidableEq α]"),
    "kernel_taxa_bound": ("Incidence", "kernel_taxa_bound", "{α : Type} [DecidableEq α]"),
    "kernel_record_bound": ("Incidence", "kernel_record_bound", "{α : Type} [DecidableEq α]"),
    "kernel_size": ("Incidence", "kernel_size", "{α : Type} [DecidableEq α]"),
    "partial_fork": ("Recurrence", "partial_fork", "{α : Type} [DecidableEq α]"),
    "partial_display": ("Recurrence", "partial_display", "{α : Type}"),
    "split_recurrence": ("Recurrence", "split_recurrence", "{α : Type} [DecidableEq α]"),
    "full_display": ("Recurrence", "full_display", "{α : Type} [DecidableEq α]"),
    "search_correct": ("Recurrence", "search_correct", "{α : Type} [DecidableEq α]"),
    "solve_iff": ("Recurrence", "solve_iff", "{α : Type} [DecidableEq α]"),
    "table_entry": ("Tabulate", "table_entry", "{α : Type} [DecidableEq α]"),
    "table_correct": ("Tabulate", "table_correct", "{α : Type} [DecidableEq α]"),
    "split_count": ("Cost", "split_count", "{α : Type}"),
    "table_bounds": ("Tabulate", "table_bounds", "{α : Type} [DecidableEq α]"),
    "kernel_work": ("Cost", "kernel_work", "{α : Type}"),
    "balanced_active": ("Expansion", "balanced_active", "{α : Type}"),
    "balanced_nodup": ("Expansion", "balanced_nodup", "{α : Type}"),
    "balanced_single": ("Expansion", "balanced_single", "{α : Type}"),
    "balanced_equivalence": ("Expansion", "balanced_equivalence", "{α : Type}"),
    "balance_size": ("Threshold", "balance_size", "{α : Type}"),
    "balance_frequency": ("Threshold", "balance_frequency", "{α : Type} [DecidableEq α]"),
    "balance_slack": ("Threshold", "balance_slack", "{α : Type} [DecidableEq α]"),
    "balanced_power": ("Threshold", "balanced_power", "{α : Type} [DecidableEq α]"),
    "joint_floor": ("Boundary", "joint_floor", "{α : Type} [DecidableEq α]"),
    "incompatible_splits": ("Boundary", "incompatible_splits", "{α : Type}"),
    "beyond_floor": ("Boundary", "beyond_floor", ""),
    "unique_padTree": ("Padding", "unique_padTree", "{α : Type}"),
    "display_old": ("Padding", "display_old", "{α : Type}"),
    "display_new": ("Padding", "display_new", "{α : Type}"),
    "padding_iff": ("Padding", "padding_iff", "{α : Type}"),
    "padInput_length": ("Quantities", "padInput_length", "{α : Type}"),
    "padTaxa_length": ("Quantities", "padTaxa_length", "{α : Type}"),
    "common_occurrences": ("Quantities", "common_occurrences", "{α : Type}"),
    "rare_occurrences": ("Quantities", "rare_occurrences", "{α : Type}"),
    "nodup_padTaxa": ("Quantities", "nodup_padTaxa", "{α : Type}"),
    "nodup_padInput": ("Quantities", "nodup_padInput", "{α : Type}"),
    "all_valid": ("Quantities", "all_valid", "{α : Type}"),
    "preserves_birooted": ("Quantities", "preserves_birooted", "{α : Type}"),
    "preserves_exactly_one_root": ("Quantities", "preserves_exactly_one_root", "{α : Type}"),
    "active_padding": ("Quantities", "active_padding", "{α : Type}"),
    "fresh_adjacent": ("Quantities", "fresh_adjacent", "{α : Type}"),
    "connected_padding": ("Quantities", "connected_padding", "{α : Type}"),
    "polynomial_padding": ("Quantities", "polynomial_padding", "{α : Type}"),
    "polynomial_size": ("Quantities", "polynomial_size", "{α : Type}"),
    "ordinary_size": ("Block", "ordinary_size", "{α : Type} [DecidableEq α]"),
    "block_length": ("Block", "block_length", "{α : Type}"),
    "block_member": ("Block", "block_member", "{α : Type}"),
    "block_nodup": ("Block", "block_nodup", "{α : Type}"),
    "block_pair": ("Block", "block_pair", "{α : Type}"),
    "block_hits": ("Block", "block_hits", "{α : Type} [DecidableEq α]"),
    "augment_iff": ("Augment", "augment_iff", "{α : Type} [DecidableEq α] {L : List α} {Q : List (Quartet α)} {x y z : α}"),
    "augment_complete": ("Augment", "augment_complete", "{α : Type} [DecidableEq α] {L : List α} {Q : List (Quartet α)} {x y z : α}"),
    "augment_many": ("Augment", "augment_many", "{α : Type} [DecidableEq α] {L : List α} {Q : List (Quartet α)} {x y z : α}"),
    "dense_length": ("Dense", "dense_length", "{α : Type}"),
    "dense_records": ("Dense", "dense_records", "{α : Type} [DecidableEq α]"),
    "dense_active": ("Dense", "dense_active", "{α : Type} [DecidableEq α]"),
    "dense_nodup": ("Dense", "dense_nodup", "{α : Type} [DecidableEq α]"),
    "dense_single": ("Dense", "dense_single", "{α : Type} [DecidableEq α]"),
    "dense_iff": ("Dense", "dense_iff", "{α : Type} [DecidableEq α]"),
    "dense_rare": ("Dense", "dense_rare", "{α : Type} [DecidableEq α]"),
    "dense_complete": ("Dense", "dense_complete", "{α : Type} [DecidableEq α]"),
    "dense_many": ("Dense", "dense_many", "{α : Type} [DecidableEq α]"),
    "dense_quadratic": ("Dense", "dense_quadratic", "{α : Type} [DecidableEq α]"),
    "dense_power": ("Dense", "dense_power", "{α : Type} [DecidableEq α]"),
    "ambient_iff": ("Threshold", "ambient_iff", "{α : Type} [DecidableEq α]"),
    "ambient_power": ("Threshold", "ambient_power", "{α : Type} [DecidableEq α]"),
    "encode_size": ("Orders", "encode_size", "{α : Type} {m : Nat}"),
    "rank_order": ("Orders", "rank_order", "{α : Type} {m : Nat}"),
    "encode_sound": ("Orders", "encode_sound", "{α : Type} {m : Nat}"),
    "encode_complete": ("Orders", "encode_complete", "{α : Type} {m : Nat}"),
    "betweenness_iff": ("Orders", "betweenness_iff", "{α : Type} {m : Nat}"),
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
        heads[key] = (label, re.sub(r"\bTree\b", "SparseBirooted.Tree", body))
    return files, heads


def wrappers(heads, challenge):
    imports = ["DenseDefs", "TableDefs", "OrderDefs"] if challenge else ["Tabulate", "Orders"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open SparseBirooted SparseBirooted.Order",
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
