"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "FitchEditing"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "addresses_iff": ("Addresses", "addresses_iff", "{V : Type}"),
    "binary_coded": ("BinaryCode", "binary_coded", "{V : Type} {R : Rel V}"),
    "cotree_coded": ("CotreeCode", "cotree_coded", "{V : Type} {R : Rel V}"),
    "coded_models": ("Decode", "coded_models", "{V : Type} {R : Rel V}"),
    "models_iff": ("Decode", "models_iff", "{V : Type}"),
    "comb_ordered": ("Main", "comb_ordered", ""),
    "marked_comb_explains": ("Main", "marked_comb_explains", ""),
    "comb_leaf_count": ("Main", "comb_leaf_count", ""),
    "ordered_noSeries": ("Main", "ordered_noSeries", ""),
    "ordered_fitch": ("Main", "ordered_fitch", ""),
    "ordered_tournament": ("Main", "ordered_tournament", ""),
    "ordered_transitive": ("Main", "ordered_transitive", ""),
    "order_explained": ("Positions", "order_explained", "{V : Type} [Fintype V]"),
    "order_cotree": ("Positions", "order_cotree", "{V : Type} [Fintype V]"),
    "ordered_position": ("Positions", "ordered_position", "{V : Type} [Fintype V]"),
    "back_partition": ("Main", "back_partition", ""),
    "editCost_eq_literal": ("Main", "editCost_eq_literal", ""),
    "round_ordered": ("Main", "round_ordered", ""),
    "round_literal_le": ("Main", "round_literal_le", ""),
    "ordered_cost_twice": ("Main", "ordered_cost_twice", ""),
    "round_feedback_bound": ("Main", "round_feedback_bound", ""),
    "all_budget_equivalence": ("Main", "all_budget_equivalence", ""),
    "optimum_doubles": ("Main", "optimum_doubles", ""),
    "fitch_edit_iff_ranking": ("Main", "fitch_edit_iff_ranking", ""),
    "cograph_edit_iff_ranking": ("Main", "cograph_edit_iff_ranking", ""),
    "approximation_transfer": ("Main", "approximation_transfer", ""),
    "approximation_lift": ("Main", "approximation_lift", ""),
    "charge_pull": ("Editing", "charge_pull", "{V : Type} [Fintype V] {s : Shape}"),
    "backward_equal": ("Editing", "backward_equal", "{V : Type} [Fintype V] {s : Shape}"),
    "ranking_fast": ("Editing", "ranking_fast", "{V : Type} [Fintype V]"),
    "address_edits": ("Editing", "address_edits", "{V : Type} [Fintype V]"),
    "edits_fast": ("Editing", "edits_fast", "{V : Type} [Fintype V]"),
    "charge_split": ("Editing", "charge_split", "{V : Type} [Fintype V]"),
    "order_changes": ("Editing", "order_changes", "{V : Type} {T : Rel V} {w : Weight V} [Fintype V]"),
    "caps_upper": ("Editing", "caps_upper", "{V : Type} {T : Rel V} {w : Weight V} [Fintype V] {j k : ℕ}"),
    "caps_lower": ("Editing", "caps_lower", "{V : Type} {T : Rel V} {w : Weight V} [Fintype V] {j k : ℕ}"),
    "caps_fast": ("Editing", "caps_fast", "{V : Type} [Fintype V]"),
    "balanced_caps": ("Editing", "balanced_caps", "{V : Type} [Fintype V]"),
    "attained": ("Editing", "attained", "{V : Type} [Fintype V]"),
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
    imports = ["ModelDefs"] if challenge else ["Editing"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open FitchEditing",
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
