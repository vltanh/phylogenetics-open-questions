"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "SweepTracts"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "jump_reversible": ("Refresh", "jump_reversible", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "reset_mass": ("Refresh", "reset_mass", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "reset_reversible": ("Refresh", "reset_reversible", "{I A : Type*} [Fintype I] [DecidableEq A]"),
    "joint_splice": ("Splice", "joint_splice", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (d : ℝ)"),
    "reset_expansion": ("Spectral", "reset_expansion", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "level_eigenvalue": ("Spectral", "level_eigenvalue", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "profile_polynomial": ("Threshold", "profile_polynomial", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "first_threshold": ("First", "first_threshold", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "conditional_profile": ("Threshold", "conditional_profile", "{S : Type*} [Fintype S]"),
    "covariance_series": ("Covariance", "covariance_series", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "neutral_threshold": ("Threshold", "neutral_threshold", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "first_refresh": ("Killed", "first_refresh", "{S : Type*} [Fintype S]"),
    "killed_unique": ("Killed", "killed_unique", "{S : Type*} [Fintype S]"),
    "escape_from_mean": ("Neutral", "escape_from_mean", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "refresh_integral": ("Stopping", "refresh_integral", "{S : Type*} [Fintype S]"),
    "two_sides": ("Stopping", "two_sides", "{S : Type*} [Fintype S]"),
    "energy_formula": ("Energy", "energy_formula", "{S : Type*} [Fintype S]"),
    "neutral_energy_bound": ("Energy", "neutral_energy_bound", "{S : Type*} [Fintype S]"),
    "poisson": ("Spectral", "poisson", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "integrated_covariance": ("Covariance", "integrated_covariance", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "pair_mean": ("Cylinder", "pair_mean", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "triple_mean": ("Cylinder", "triple_mean", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "linked_pairs": ("RowPairs", "linked_pairs", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "edge_overlap": ("Edges", "edge_overlap", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "increment_bound": ("Local", "increment_bound", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "overlap_bound": ("Local", "overlap_bound", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "triplet_split": ("RowPairs", "triplet_split", "{I A : Type*} [Fintype A] [DecidableEq A]"),
    "change_product": ("Change", "change_product", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (σ : A → Bool) (ℓ : I) (hℓ : fairVote w σ ℓ) (S : Finset I) (hs : ℓ ∉ S)"),
    "change_bound": ("Change", "change_bound", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (σ : A → Bool) (ℓ : I) (hℓ : fairVote w σ ℓ) (S : Finset I) (hs : ℓ ∉ S)"),
    "root_mean": ("TreeMean", "root_mean", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (σ : A → Bool) (last : I)"),
    "branch_mean": ("TreeMean", "branch_mean", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (σ : A → Bool) (last : I)"),
    "neutral_match": ("TreeCovariance", "neutral_match", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (s : List (A → I)) (S : Finset I) (pick : (I → A) → A × A × A) (h : branchValid w σ last ρ S s) (hp : terminal w S pick)"),
    "root_covariance": ("Root", "root_covariance", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nontrivial A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a) (σ : A → Bool) (last : I) (d : ℝ) (hd : 0 < d)"),
    "branch_covariance": ("Branch", "branch_covariance", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nontrivial A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a) (σ : A → Bool) (last : I) (d : ℝ) (hd : 0 < d)"),
    "neutral_tree_covariance": ("TreeCovariance", "neutral_tree_covariance", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a) (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (s : List (A → I)) (S : Finset I) (pick : (I → A) → A × A × A) (h : branchValid w σ last ρ S s) (hp : terminal w S pick)"),
    "integrated_envelope": ("NeutralWidth", "integrated_envelope", ""),
    "neutral_width": ("NeutralWidth", "neutral_width", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "neutral_chromosome": ("Neutral", "neutral_chromosome", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "founder": ("Trace", "founder", "{I A : Type*}"),
    "core_certificate": ("Trace", "core_certificate", "{I A : Type*} [DecidableEq I]"),
    "tree_marker": ("Marker", "tree_marker", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (σ : A → Bool) (last : I) (ρ : List (RootRows A I))"),
    "neutral_survival": ("Profile", "neutral_survival", "{A : Type*} [Fintype A] [DecidableEq A]"),
    "preserved_pair": ("Profile", "preserved_pair", "{I A : Type*} [Fintype A] [DecidableEq A]"),
    "hard_sweep_profile": ("Profile", "hard_sweep_profile", "{I A : Type*} [Fintype A] [DecidableEq A]"),
    "sweep_profile": ("Mixture", "sweep_profile", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (s : List (A → I)) (μ : (I → A) → ℝ)"),
    "sweep_gain": ("Gain", "sweep_gain", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nontrivial A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a) (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (S : Finset I) (r s z : List (A → I)) (h : branchValid w σ last ρ S (r ++ s ++ z)) (pick : (I → A) → A × A × A) (hp : terminal w S pick)"),
    "sweep_centre": ("First", "sweep_centre", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nontrivial A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a) (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (S : Finset I) (r s z : List (A → I)) (h : branchValid w σ last ρ S (r ++ s ++ z)) (pick : (I → A) → A × A × A) (hp : terminal w S pick) (μ : (I → A) → ℝ) (hμ : founding s μ)"),
    "sweep_first": ("First", "sweep_first", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nontrivial A] (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a) (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (S : Finset I) (r s z : List (A → I)) (h : branchValid w σ last ρ S (r ++ s ++ z)) (pick : (I → A) → A × A × A) (hp : terminal w S pick) (μ : (I → A) → ℝ) (hμ : founding s μ)"),
    "switch_probability": ("Entrance", "switch_probability", "{I A : Type*} [DecidableEq I] [DecidableEq A]"),
    "visits_bound": ("Visits", "visits_bound", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (r t : List (A → I)) (a b : A) (δ : ℝ)"),
    "simultaneous_capture": ("Trace", "simultaneous_capture", "{I A : Type*} [DecidableEq I]"),
    "grid_survival": ("Hold", "grid_survival", "{I A : Type*} [DecidableEq I] [DecidableEq A] [Fintype I] [Fintype A] (w : I → A → ℝ) (r t s : List (A → I)) (a b : A) (δ : ℝ)"),
    "visited_mean": ("Entrance", "visited_mean", "{A W : Type*} [DecidableEq A] [Fintype W]"),
    "reset_derivative": ("Grid", "reset_derivative", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw' : ∀ i, ∑ c, w i c = 1) (u : (I → A) → ℝ)"),
    "grid_upper": ("Grid", "grid_upper", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i c, 0 ≤ w i c) (hw' : ∀ i, ∑ c, w i c = 1) (C : (I → A) → Bool) (u : (I → A) → ℝ) (hu : killed (jump w) C 0 (fun x => score C x) u)"),
    "sweep_reach": ("Grid", "sweep_reach", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (w : I → A → ℝ) (hw : ∀ i c, 0 ≤ w i c) (hw' : ∀ i, ∑ c, w i c = 1) (C : (I → A) → Bool) (u : (I → A) → ℝ) (hu : killed (jump w) C 0 (fun x => score C x) u)"),
    "sweep_chromosome": ("Swept", "sweep_chromosome", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "depth_bound": ("Rates", "depth_bound", ""),
    "root_depth": ("Rates", "root_depth", ""),
    "finite_comparison": ("Rates", "finite_comparison", ""),
    "hard_sweep_comparison": ("Comparison", "hard_sweep_comparison", "{I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]"),
    "small_window": ("Rates", "small_window", ""),
    "vanishing_ratios": ("Rates", "vanishing_ratios", ""),
    "covariance_decay": ("Infinite", "covariance_decay", ""),
    "root_threshold": ("Infinite", "root_threshold", ""),
    "root_reach": ("Infinite", "root_reach", ""),
    "offspring_mean": ("Offspring", "offspring_mean", "(n : ℕ) (p : ℝ)"),
    "offspring_inverse": ("Offspring", "offspring_inverse", "(n : ℕ) (p : ℝ)"),
    "fitness_moment": ("Merit", "fitness_moment", "(n : ℕ) (w : ℝ) (k : ℕ) (hn : 0 < n) (hw : 1 < w)"),
    "zero_bound": ("Generation", "zero_bound", "(n : ℕ) (w : ℝ) (hn : 0 < n) (hw : 1 < w)"),
    "odds_growth": ("LogOdds", "odds_growth", ""),
    "drift_comparison": ("SelectionOdds", "drift_comparison", "(n : ℕ) (w : ℝ) (k : ℕ) (hw : 1 < w)"),
    "extinction": ("SelectionOdds", "extinction", "(n : ℕ) (w : ℝ) (k : ℕ) (hw : 1 < w)"),
    "merit_increase": ("Merit", "merit_increase", "(n : ℕ) (w : ℝ) (k : ℕ) (hw : 1 < w) (K : ℝ) (hk₀ : 0 < K) (hk₁ : w+1 < (w-1)*K)"),
    "absorption_bound": ("Fixation", "absorption_bound", "(n : ℕ) (w : ℝ) (hn : 0 < n) (hw : 1 < w) (K : ℝ) (hk₀ : 0 < K) (hk₁ : w+1 < (w-1)*K) (hn' : 2*K ≤ n)"),
    "fixation": ("Fixation", "fixation", "(n : ℕ) (w : ℝ) (hn : 0 < n) (hw : 1 < w) (K : ℝ) (hk₀ : 0 < K) (hk₁ : w+1 < (w-1)*K) (hn' : 2*K ≤ n)"),
    "logarithmic_window": ("Fixation", "logarithmic_window", "(n : ℕ) (w : ℝ) (hw : 1 < w) (K : ℝ) (hk₀ : 0 < K) (hk₁ : w+1 < (w-1)*K)"),
    "choose_cutoff": ("Fixation", "choose_cutoff", ""),
    "block_loss": ("Blocks", "block_loss", "(B m : ℕ) (t r u a : ℝ) (f x z : ℕ → ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (ha : 0 ≤ a) (hF : classFlow B t r a f x z) (hR : regularFrequency B m r u f)"),
    "total_loss": ("Blocks", "total_loss", "(B m : ℕ) (t r u a : ℝ) (f x z : ℕ → ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (ha : 0 ≤ a) (hF : classFlow B t r a f x z) (hR : regularFrequency B m r u f)"),
    "selected_flow": ("Flow", "selected_flow", "{A : Type*} [Fintype A] [DecidableEq A]"),
    "sweep_upper": ("Flow", "sweep_upper", "{A : Type*} [Fintype A] [DecidableEq A]"),
    "class_growth": ("Growth", "class_growth", ""),
    "path_fixation": ("Growth", "path_fixation", "{Ω : Type*} [Fintype Ω] (n B : ℕ) (w : ℝ) (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) (hn : 0 < n) (h : countLaw n B w μ K)"),
    "descendant_bound": ("Growth", "descendant_bound", "{Ω : Type*} [Fintype Ω] (n B : ℕ) (w : ℝ) (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) (hn : 0 < n) (hw : 1 < w) (h : countLaw n B w μ K)"),
    "irregular_probability": ("Growth", "irregular_probability", "{Ω : Type*} [Fintype Ω] (n B : ℕ) (w : ℝ) (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) (hn : 0 < n) (hw : 1 < w) (h : countLaw n B w μ K)"),
    "gain_upper": ("Average", "gain_upper", "{Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]"),
    "block_parameters": ("Scales", "block_parameters", ""),
    "distance_bound": ("Upper", "distance_bound", ""),
    "logarithmic_upper": ("Upper", "logarithmic_upper", ""),
    "conditional_failure": ("CountMixture", "conditional_failure", ""),
    "small_lap": ("SmallReach", "small_lap", ""),
    "small_evolution": ("Evolution", "small_evolution", ""),
    "small_excess": ("Reversal", "small_excess", ""),
    "threshold_reversal": ("Reversal", "threshold_reversal", ""),
    "binary_step": ("Lumping", "binary_step", ""),
    "projected_good": ("Lumping", "projected_good", ""),
    "pair_flip": ("Lumping", "pair_flip", ""),
    "count_flips": ("Lumping", "count_flips", ""),
    "root_flips": ("Lumping", "root_flips", ""),
    "small_solution": ("SmallReach", "small_solution", ""),
    "width_reversal": ("SmallReach", "width_reversal", ""),
    "concordance_profile": ("Main", "concordance_profile", ""),
    "overlay_covariance": ("Main", "overlay_covariance", ""),
    "integrated_concordance_gain": ("Main", "integrated_concordance_gain", ""),
    "overlay_reach": ("Overlay", "overlay_reach", ""),
    "independent_reach": ("Overlay", "independent_reach", "{X W : Type*} [MeasurableSpace X] [MeasurableSpace W]"),
    "independent_transform": ("Overlay", "independent_transform", "{X W : Type*} [MeasurableSpace X] [MeasurableSpace W]"),
    "one_sided_mean_addition": ("Main", "one_sided_mean_addition", ""),
    "exponential_mean": ("Overlay", "exponential_mean", ""),
    "exponential_core_transform": ("Main", "exponential_core_transform", ""),
    "markov_capture_transform": ("Main", "markov_capture_transform", ""),
    "conditional_transform": ("Overlay", "conditional_transform", ""),
    "markov_mean": ("Overlay", "markov_mean", ""),
    "concordant_conditional_gain": ("Main", "concordant_conditional_gain", ""),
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
                assert imp == "Mathlib" or imp.startswith(("Mathlib.", "Lean.", "Init.")) or imp.endswith("Defs"), imp
    heads = {}
    for key, (module, reference, section) in TARGETS.items():
        name = reference.rsplit(".", 1)[1] if "." in reference else reference
        pattern = (r"^/-- [\x60]([\w:]+)[\x60] [^\n]*? -/\ntheorem " +
                   re.escape(name) + r"\b([\s\S]*?)(?: := by| :=| where)\n")
        ((label, body),) = re.findall(pattern, sources[module], re.M)
        assert "\ntheorem " not in body, name
        if section:
            body = " " + section + "\n    " + body.strip()
        body = " " + body.lstrip()
        heads[key] = (label, body)
    return files, heads


def wrappers(heads, challenge):
    imports = ["CountDefs", "GridDefs", "OverlayDefs", "SelectionDefs", "RapidDefs", "SmallDefs"] if challenge else [
        "Comparison", "Fixation", "Overlay", "Reversal", "Upper", "Infinite", "Lumping", "Stopping", "CountMixture"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open SweepTracts",
            "open MeasureTheory Filter Topology", "open scoped BigOperators", ""]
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
