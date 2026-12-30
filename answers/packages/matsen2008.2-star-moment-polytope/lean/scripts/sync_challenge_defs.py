"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "StarMoments"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "character_orthogonal": ("Walsh", "character_orthogonal", ""),
    "reconstruct": ("Sites", "reconstruct", "{n : ℕ}"),
    "fourier_marginal": ("Walsh", "fourier_marginal", ""),
    "site_transform": ("Sites", "site_transform", "{n : ℕ}"),
    "bernoulli_table": ("Sites", "bernoulli_table", "{n : ℕ}"),
    "closed_law": ("CFN", "closed_law", "{n : ℕ}"),
    "closed_iff_star": ("CFN", "closed_iff_star", "{n : ℕ}"),
    "inverse_upper": ("Inversion", "inverse_upper", "{n : ℕ}"),
    "upper_inverse": ("Inversion", "upper_inverse", "{n : ℕ}"),
    "star_completion": ("Polytope", "star_completion", "{n : ℕ}"),
    "feasible_shift": ("Join", "feasible_shift", "{ι : Type} [Fintype ι]"),
    "rows_spec": ("MinimalRows", "rows_spec", "{ι : Type} [Fintype ι]"),
    "surviving_pair": ("Adjacency", "surviving_pair", "{ι : Type} [Fintype ι] {l : List (ι → ℝ)} {a b g : ι → ℝ}"),
    "next_rows": ("Adjacency", "next_rows", "{ι : Type} [Fintype ι]"),
    "balanced_odd": ("Polytope", "balanced_odd", "{n : ℕ}"),
    "full_rows_iff": ("Polytope", "full_rows_iff", "{n : ℕ}"),
    "full_iff_halfspaces": ("Polytope", "full_iff_halfspaces", "{n : ℕ}"),
    "score_endpoints": ("Polytope", "score_endpoints", "{n : ℕ}"),
    "closed_iff_halfspaces": ("CFN", "closed_iff_halfspaces", "{n : ℕ}"),
    "facet_iff": ("Faces", "facet_iff", "{n : ℕ}"),
    "normal_facet": ("Faces", "normal_facet", "{n : ℕ}"),
    "facet_form": ("Faces", "facet_form", "{n : ℕ}"),
    "outside_normalized": ("Clash", "outside_normalized", "{n k m : ℕ} (f : Locations k m ↪ Fin n) (a : Choices k m)"),
    "outside_not_star": ("Clash", "outside_not_star", "{n k m : ℕ} (f : Locations k m ↪ Fin n) (a : Choices k m)"),
    "average_star": ("LowerBound", "average_star", "{n k m : ℕ}"),
    "rejection_count": ("LowerBound", "rejection_count", "{n k m : ℕ}"),
    "halfspace_count": ("LowerBound", "halfspace_count", "{n k m : ℕ}"),
    "rows_lower_bound": ("LowerBound", "rows_lower_bound", "{n k m : ℕ}"),
    "rows_upper_bound": ("LowerBound", "rows_upper_bound", ""),
    "irredundant": ("Irredundant", "irredundant", "{n : ℕ}"),
    "bad_pattern": ("OutsideTables", "bad_pattern", "{n k m : ℕ}"),
    "positive_count": ("PositiveTables", "positive_count", "{n k m : ℕ}"),
    "packing_exponent_le": ("Packing", "packing_exponent_le", "{n k m : ℕ}"),
    "packing_exponent": ("Packing", "packing_exponent", "{n : ℕ}"),
    "rejection_floor": ("Packing", "rejection_floor", "{n : ℕ}"),
    "halfspace_floor": ("Packing", "halfspace_floor", "{n : ℕ}"),
    "rows_floor": ("Packing", "rows_floor", "{n : ℕ}"),
    "positive_floor": ("Packing", "positive_floor", "{n : ℕ}"),
    "monochromatic_weight": ("Automatic", "monochromatic_weight", "{n : ℕ}"),
    "site_support": ("Automatic", "site_support", "{n : ℕ}"),
    "site_row_unique": ("Automatic", "site_row_unique", "{n : ℕ}"),
    "site_row_mem": ("Automatic", "site_row_mem", "{n : ℕ}"),
    "automatic_rows_iff": ("Automatic", "automatic_rows_iff", "{n : ℕ}"),
    "automatic_site_score": ("Automatic", "automatic_site_score", "{n : ℕ}"),
    "automatic_rows_card": ("Automatic", "automatic_rows_card", "{n : ℕ}"),
    "positive_rows_card": ("Automatic", "positive_rows_card", "{n : ℕ}"),
    "positive_site_count": ("ThroughRows", "positive_site_count", "{n : ℕ}"),
    "full_profile_count": ("ThroughRows", "full_profile_count", "{n : ℕ}"),
    "through_origin_count": ("ThroughRows", "through_origin_count", "{n : ℕ}"),
    "through_profile_count": ("ThroughRows", "through_profile_count", "{n : ℕ}"),
    "positive_site_iff": ("SiteMinimum", "positive_site_iff", "{n : ℕ}"),
    "normalized_site_minimum": ("SiteMinimum", "normalized_site_minimum", "{n : ℕ}"),
    "tight_count": ("AllSites", "tight_count", "{n : ℕ}"),
    "all_site_count": ("AllSites", "all_site_count", "{n : ℕ}"),
    "all_site_minimum": ("AllSites", "all_site_minimum", "{n : ℕ}"),
    "common_profiles": ("Midpoints", "common_profiles", "{n : ℕ}"),
    "midpoint_profiles": ("Midpoints", "midpoint_profiles", "{n : ℕ}"),
    "midpoint_positive": ("Midpoints", "midpoint_positive", "{n : ℕ}"),
    "force_step": ("BalanceJump", "force_step", "{n : ℕ}"),
    "terminal_layer": ("StepRows", "terminal_layer", "{n : ℕ} {R U : Subsets n} {k : ℕ}"),
    "attach_layer": ("StepRows", "attach_layer", "{n : ℕ} {R U : Subsets n} {k : ℕ}"),
    "lift_layer": ("LiftRows", "lift_layer", "{n : ℕ} {R U : Subsets n} {k : ℕ} {p q : Profile n} {a : Subsets n → Fin n}"),
    "descend_support": ("LiftRows", "descend_support", "{n : ℕ} {R U : Subsets n} {k : ℕ} {p q : Profile n}"),
    "row_family": ("LayerFamily", "row_family", "{n : ℕ} {R U C : Subsets n} {k : ℕ}"),
    "row_at": ("LayerFamily", "row_at", "{n : ℕ}"),
    "subset_row_count": ("FacetGrowth", "subset_row_count", "{n : ℕ}"),
    "central_bound": ("FacetGrowth", "central_bound", ""),
    "double_exponential_rows": ("FacetGrowth", "double_exponential_rows", "{n : ℕ}"),
    "double_exponential_profile_count": ("FacetGrowth", "double_exponential_profile_count", "{n : ℕ}"),
    "double_exponential_positive_count": ("FacetGrowth", "double_exponential_positive_count", "{n : ℕ}"),
    "oscillating_scalar": ("Scalar", "oscillating_scalar", ""),
    "radial_parity": ("Radial", "radial_parity", "{n : ℕ} {R : Subsets n}"),
    "shell_balance_core": ("Shells", "shell_balance_core", "{n : ℕ}"),
    "forced_shells": ("Oscillation", "forced_shells", ""),
    "marked_layer": ("MarkedRows", "marked_layer", "{n : ℕ} {R : Subsets n} {s : ℕ → ℝ} {a : Subsets n → Fin n}"),
    "marked_family": ("MarkedSupport", "marked_family", "{n : ℕ} {R : Subsets n} {s : ℕ → ℝ}"),
    "marked_row_count": ("CentralGrowth", "marked_row_count", "{n : ℕ}"),
    "central_marked": ("CentralGrowth", "central_marked", "{n : ℕ}"),
    "central_marked_estimate": ("CentralGrowth", "central_marked_estimate", ""),
    "central_profile_count": ("CentralGrowth", "central_profile_count", "{n : ℕ}"),
    "central_symmetric_count": ("CentralGrowth", "central_symmetric_count", "{n : ℕ}"),
    "projection_iff_halfspaces": ("Polygon", "projection_iff_halfspaces", ""),
    "halfspaces_certificate": ("Polygon", "halfspaces_certificate", ""),
    "certificate_projection": ("Polygon", "certificate_projection", ""),
    "full_projection_iff_halfspaces": ("FullStar", "full_projection_iff_halfspaces", ""),
    "normalized_four": ("Polygon", "normalized_four", ""),
    "normalized_five": ("Polygon", "normalized_five", ""),
    "robust_nonmembership": ("Obstructions", "robust_nonmembership", ""),
    "flat_star_of_threshold": ("FullStar", "flat_star_of_threshold", ""),
    "full_flat_iff": ("FullStar", "full_flat_iff", ""),
    "degree_two_fourier": ("Walsh", "degree_two_fourier", ""),
    "degree_two_density_formula": ("Walsh", "degree_two_density_formula", ""),
    "five_mass_probability": ("Obstructions", "five_mass_probability", ""),
    "five_moments_exact": ("Obstructions", "five_moments_exact", ""),
    "quintet_mass": ("Marginals", "quintet_mass", ""),
    "quintet_four_marginal_star": ("FullStar", "quintet_four_marginal_star", ""),
    "quintet_full_not_star": ("FullStar", "quintet_full_not_star", ""),
    "every_proper_marginal_obstruction": ("FullStar", "every_proper_marginal_obstruction", ""),
    "closed_obstruction": ("Marginals", "closed_obstruction", ""),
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
    imports = ["WitnessDefs", "LayerDefs", "PositiveDefs", "RadialDefs"] if challenge else ["Adjacency", "Faces", "Irredundant", "Packing", "Marginals", "FacetGrowth", "SiteMinimum", "AllSites", "Midpoints", "CentralGrowth"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open StarMoments",
            "open scoped BigOperators", "open scoped Classical", ""]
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
