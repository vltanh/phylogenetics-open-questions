"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "OneComponentNormal"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "normal_iff_no_comparable_equal_marks": ("Ancestry", "Core.normal_iff_no_comparable_equal_marks", ""),
    "canonical_iso_iff_eq": ("Basic", "Core.canonical_iso_iff_eq", ""),
    "unique_canonical_representative": ("Normalization", "Core.unique_canonical_representative", ""),
    "mem_objects_iff": ("Basic", "Core.mem_objects_iff", ""),
    "mem_profileObjects_iff": ("Recurrence", "Core.mem_profileObjects_iff", ""),
    "exists_read": ("GraphRead", "Network.exists_read", "{X : Finset ℕ} {k : ℕ}"),
    "canonical_read": ("GraphPaths", "Network.canonical_read", "{X : Finset ℕ} {k : ℕ}"),
    "graph_structure": ("GraphFacts", "Network.graph_structure", ""),
    "normal_read_iff": ("GraphPaths", "Network.normal_read_iff", ""),
    "iso_iff_root": ("GraphIso", "Network.iso_iff_root", ""),
    "iso_labels": ("GraphFacts", "Network.iso_labels", ""),
    "folding_iff": ("GraphCount", "Network.folding_iff", ""),
    "graph_equiv": ("GraphCount", "Network.graph_equiv", ""),
    "graph_count": ("GraphCount", "Network.graph_count", ""),
    "exists_chain_of_one_leaf": ("Extremal", "Core.exists_chain_of_one_leaf", ""),
    "two_leaves_le_of_reticulation": ("Extremal", "Core.two_leaves_le_of_reticulation", ""),
    "matches_two_leaves_iff": ("Extremal", "Core.matches_two_leaves_iff", ""),
    "matches_two_leaves_unique": ("Extremal", "Core.matches_two_leaves_unique", ""),
    "count_two_leaves": ("Extremal", "Core.count_two_leaves", ""),
    "extremal_count_formula": ("Extremal", "Core.extremal_count_formula", ""),
    "graph_extreme": ("GraphCount", "Network.graph_extreme", ""),
    "profileCount_recurrence": ("Recurrence", "Core.profileCount_recurrence", ""),
    "profileCount_relabel": ("Relabel", "Core.profileCount_relabel", ""),
    "count_eq_scalarCount": ("Relabel", "Core.count_eq_scalarCount", ""),
    "networkCount_eq_choose_mul": ("Relabel", "Core.networkCount_eq_choose_mul", ""),
    "card_leafSplits_fiber": ("SplitCount", "Core.card_leafSplits_fiber", ""),
    "decode_encodeMarks": ("MarkSplit", "Core.decode_encodeMarks", ""),
    "encode_decodeMarks": ("MarkSplit", "Core.encode_decodeMarks", ""),
    "sum_markCodes_apply_card": ("MarkSplit", "Core.sum_markCodes_apply_card", ""),
    "scalarCount_recurrence": ("Scalar", "Core.scalarCount_recurrence", ""),
    "countDP_eq_profileCount": ("Recurrence", "Core.countDP_eq_profileCount", ""),
    "exactCount_eq_count": ("Recurrence", "Core.exactCount_eq_count", ""),
    "networkCountDP_correct": ("Recurrence", "Core.networkCountDP_correct", ""),
    "scalarDP_eq_scalarCount": ("ScalarDP", "Core.scalarDP_eq_scalarCount", ""),
    "scalarNetworkCount_correct": ("ScalarDP", "Core.scalarNetworkCount_correct", ""),
    "single_factor": ("Insert", "Core.single_factor", ""),
    "paired_recurrence": ("Table", "Core.paired_recurrence", ""),
    "table_correct": ("Table", "Core.table_correct", ""),
    "tabulated_correct": ("Table", "Core.tabulated_correct", ""),
    "table_summands": ("TableBounds", "Core.table_summands", ""),
    "single_leaf": ("Boundary", "Core.single_leaf", ""),
    "two_with_singles": ("Boundary", "Core.two_with_singles", ""),
    "three_ordinary": ("Boundary", "Core.three_ordinary", ""),
    "graph_near_extreme": ("Boundary", "Core.graph_near_extreme", ""),
    "graph_positive": ("TableBounds", "Core.graph_positive", ""),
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
    imports = ["GraphDefs","CountingDefs","TableDefs"] if challenge else ["Main"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open OneComponentNormal OneComponentNormal.Core",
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
