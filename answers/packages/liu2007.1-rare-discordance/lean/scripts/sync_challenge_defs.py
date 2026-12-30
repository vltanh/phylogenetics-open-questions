"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "RareDiscordance"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "blend_law": ("Contamination", "blend_law", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "pooled_laws": ("Channels", "pooled_laws", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Y : Type*} [Fintype Y]"),
    "mechanism_law": ("Mechanisms", "mechanism_law", "{X J : Type*} [Fintype J]"),
    "mechanism_alias": ("Channels", "mechanism_alias", "{X K : Type*} [Field K]"),
    "mechanism_identifiability": ("Mechanisms", "mechanism_identifiability", "{X J : Type*} [Fintype J]"),
    "kingman_falls": ("ClockLayers", "kingman_falls", ""),
    "layer_law": ("ClockLayers", "layer_law", "{X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}"),
    "branch_law": ("ClockLayers", "branch_law", "{X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}"),
    "branch_endpoints": ("ClockLayers", "branch_endpoints", "{X : Type*} [Fintype X]"),
    "branch_forward": ("BranchEquation", "branch_forward", "{X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}"),
    "branch_unique": ("BranchEquation", "branch_unique", "{X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}"),
    "branch_mode": ("ScoreEvolution", "branch_mode", "{X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}"),
    "terminal_conservation": ("ScoreEvolution", "terminal_conservation", "{X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}"),
    "phase_projection": ("Projection", "phase_projection", "{X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}"),
    "beta_integral": ("BetaMoments", "beta_integral", ""),
    "beta_product": ("Integration", "beta_product", "{I : Type*} [Fintype I]"),
    "dirichlet_split": ("BetaMoments", "dirichlet_split", ""),
    "predictive_update": ("Predictive", "predictive_update", "{m : ℕ}"),
    "predictive_mass": ("Predictive", "predictive_mass", "{m : ℕ}"),
    "integrated_propagate": ("Integration", "integrated_propagate", "{I X : Type*} [Fintype I] [Fintype X]"),
    "propagate_assignments": ("Integration", "propagate_assignments", "{I X : Type*} [Fintype X]"),
    "count_update_expansion": ("Counting", "count_update_expansion", ""),
    "integrated_count_expansion": ("Counting", "integrated_count_expansion", ""),
    "full_evidence": ("Posterior", "full_evidence", "{m : ℕ}"),
    "marker_posterior": ("Posterior", "marker_posterior", "{m : ℕ}"),
    "posterior_count": ("Posterior", "posterior_count", "{m n : ℕ}"),
    "count_binomial": ("Predictive", "count_binomial", "{m : ℕ}"),
    "prior_tail": ("Truncation", "prior_tail", "{m : ℕ}"),
    "binomial_truncation": ("Truncation", "binomial_truncation", ""),
    "dominance": ("Contamination", "dominance", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "mixture_dominance": ("Results", "mixture_dominance", ""),
    "cutoff_exists": ("Contamination", "cutoff_exists", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "least_mass": ("Contamination", "least_mass", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "least_affected_mass": ("Results", "least_affected_mass", ""),
    "event_bound": ("Triples", "event_bound", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "attaining_side": ("Contamination", "attaining_side", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "intersection": ("Contamination", "intersection", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "overlap_threshold": ("Results", "overlap_threshold", ""),
    "robust_gap": ("Contamination", "robust_gap", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "event_separation": ("Results", "event_separation", ""),
    "normalized_law": ("Posterior", "normalized_law", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "posterior_bounds": ("Posterior", "posterior_bounds", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "posterior_distance": ("Posterior", "posterior_distance", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "channel_mass": ("Channels", "channel_mass", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Y : Type*} [Fintype Y]"),
    "channel_mean": ("Channels", "channel_mean", "{X K : Type*} [Fintype X] [Field K] {Y : Type*} [Fintype Y]"),
    "channel_event": ("Channels", "channel_event", "{X K : Type*} [Fintype X] [Field K] {Y : Type*} [Fintype Y]"),
    "inverse_gap": ("Channels", "inverse_gap", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Y : Type*} [Fintype Y]"),
    "observable_overlap": ("Channels", "observable_overlap", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Y : Type*}"),
    "clade_characterization": ("Hierarchies", "clade_characterization", "{Y : Type*} [Fintype Y] {C : Finset (Finset Y)}"),
    "hierarchy_separation": ("Hierarchies", "hierarchy_separation", "{Y : Type*} [Fintype Y] {C D : Finset (Finset Y)}"),
    "restricted_distance": ("Triples", "restricted_distance", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "common_component": ("Triples", "common_component", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "triple_distance": ("Triples", "triple_distance", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "triple_minimum_distance": ("Results", "triple_minimum_distance", ""),
    "topology_separation": ("Hierarchies", "topology_separation", "{Y X : Type*} [Fintype Y] [Fintype X] {C D : Finset (Finset Y)}"),
    "uniform_recovery": ("Hierarchies", "uniform_recovery", "{Y X : Type*} [Fintype Y] [Fintype X] {C D : Finset (Finset Y)}"),
    "sharp_threshold": ("Triples", "sharp_threshold", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "lower_deviation": ("Concentration", "lower_deviation", "{Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}"),
    "simultaneous": ("Concentration", "simultaneous", "{Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}"),
    "calibrated_radius": ("Concentration", "calibrated_radius", ""),
    "adequacy": ("Tests", "adequacy", "{Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}"),
    "pairwise_error": ("Tests", "pairwise_error", "{Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}"),
    "triple_margin": ("Channels", "triple_margin", "{X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]"),
    "triple_recovery": ("Concentration", "triple_recovery", "{Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}"),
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
    imports = [
        "PosteriorDefs", "ClockDefs", "MechanismDefs", "ContinuousDefs", "CladeDefs"
    ] if challenge else [
        "Mechanisms", "Projection", "Integration", "Posterior", "Results",
        "Hierarchies", "Tests"
    ]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open RareDiscordance",
            "open MeasureTheory ProbabilityTheory", "open scoped BigOperators", ""]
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
