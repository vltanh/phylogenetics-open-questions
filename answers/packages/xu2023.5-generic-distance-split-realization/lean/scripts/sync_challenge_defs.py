"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "DistanceSplit"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "cut_bound": ("Bridge", "Gate.cut_bound", ""),
    "outside": ("Bridge", "Gate.outside", "{V S : Type*} [DecidableEq V]"),
    "inside": ("Bridge", "Gate.inside", "{V S : Type*} [DecidableEq V]"),
    "switched_cuts": ("Bridge", "Gate.switched_cuts", "{V S : Type*} [DecidableEq V]"),
    "bridge_bound": ("Bridge", "Gate.bridge_bound", "{V S : Type*} [DecidableEq V]"),
    "choices": ("Witness", "Gate.choices", ""),
    "binary": ("Witness", "Gate.binary", ""),
    "level": ("Witness", "Gate.level", ""),
    "valid": ("Witness", "Gate.valid", ""),
    "switched_table": ("Witness", "Gate.switched_table", ""),
    "distance_table": ("Witness", "Gate.distance_table", ""),
    "strict_table": ("Witness", "Gate.strict_table", ""),
    "retained": ("Witness", "Gate.retained", ""),
    "separates": ("Witness", "Gate.separates", ""),
    "counterexample": ("Witness", "Gate.counterexample", ""),
    "separation_radius": ("Witness", "Gate.separation_radius", ""),
    "five_taxon_separator_table": ("Main", "five_taxon_separator_table", ""),
    "crossing_face": ("Main", "crossing_face", ""),
    "closure_preserves_separator": ("Main", "closure_preserves_separator", ""),
    "mean_pair_formula": ("Main", "mean_pair_formula", ""),
    "contribution_positive": ("Main", "contribution_positive", ""),
    "contribution_zero": ("Main", "contribution_zero", ""),
    "one_topology_four_point": ("Main", "one_topology_four_point", ""),
    "two_topology_unique_max": ("Main", "two_topology_unique_max", ""),
    "switching_weight_positive": ("Main", "switching_weight_positive", ""),
    "weight_sum": ("Recovery", "weight_sum", ""),
    "switching_weight_boundary": ("Main", "switching_weight_boundary", ""),
    "boundary_mean": ("Main", "boundary_mean", ""),
    "pair_poly_evaluation": ("Main", "pair_poly_evaluation", ""),
    "difference_at_boundary": ("Main", "difference_at_boundary", ""),
    "difference_poly_nonzero_witness": ("Main", "difference_poly_nonzero_witness", ""),
    "two_topologies_hit_pair": ("Main", "two_topologies_hit_pair", ""),
    "mixed_difference_nonzero": ("Main", "mixed_difference_nonzero", ""),
    "pair_indices_distinct": ("Main", "pair_indices_distinct", ""),
    "pair_indices_complete": ("Main", "pair_indices_complete", ""),
    "exception_polynomial_nonzero": ("Main", "exception_polynomial_nonzero", ""),
    "off_exception_pairwise": ("Main", "off_exception_pairwise", ""),
    "eval_specialize": ("Recovery", "eval_specialize", ""),
    "fixed_nonzero": ("Recovery", "fixed_nonzero", ""),
    "radial_finite": ("Null", "radial_finite", ""),
    "regular_poly": ("Null", "regular_poly", ""),
    "regular_exception": ("Recovery", "regular_exception", ""),
    "distinct_pair_sums_reject_four_point": ("Main", "distinct_pair_sums_reject_four_point", ""),
    "resolved_if_common": ("Recovery", "resolved_if_common", ""),
    "common_if_missing": ("Recovery", "common_if_missing", ""),
    "pointwise_agreement": ("Recovery", "pointwise_agreement", ""),
    "generic_agreement": ("Recovery", "generic_agreement", ""),
    "pair_sum_error": ("Main", "pair_sum_error", ""),
    "stable_pair_equality": ("Main", "stable_pair_equality", ""),
    "stable_pair_order": ("Main", "stable_pair_order", ""),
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
                assert imp.startswith("Mathlib.") or imp.endswith("Defs"), imp
    heads = {}
    for key, (module, reference, section) in TARGETS.items():
        name = reference.rsplit(".", 1)[1] if "." in reference else reference
        pattern = (r"^/-- [\x60]([\w:]+)[\x60] [^\n]*? -/\ntheorem " +
                   re.escape(name) + r"\b([\s\S]*?)(?: := by| :=| where)\n")
        ((label, body),) = re.findall(pattern, sources[module], re.M)
        assert "\ntheorem " not in body, name
        if section:
            body = " " + section + "\n    " + body.strip()
        heads[key] = (label, body.replace("_hε", "hε"))
    return files, heads


def wrappers(heads, challenge):
    imports = ["LocusDefs","BridgeDefs"] if challenge else ["Recovery", "Witness"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open DistanceSplit DistanceSplit.Gate",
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
