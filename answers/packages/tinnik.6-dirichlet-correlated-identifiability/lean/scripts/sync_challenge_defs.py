"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "CorrelatedToB"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "draw_stochastic": ("Routing", "draw_stochastic", ""),
    "route_permutation": ("Routing", "route_permutation", ""),
    "routing_completion_mass": ("Routing", "routing_completion_mass", ""),
    "routing_vertices": ("Routing", "routing_vertices", ""),
    "single_lineage": ("Routing", "single_lineage", ""),
    "independent_draw": ("Routing", "independent_draw", ""),
    "common_pure_draw": ("Routing", "common_pure_draw", ""),
    "program_polynomial": ("Programs", "program_polynomial", "{σ : Type*}"),
    "program_unitInterval": ("Programs", "program_unitInterval", "{σ : Type*}"),
    "first_merger_mass": ("Programs", "first_merger_mass", ""),
    "one_lineage_program": ("Programs", "one_lineage_program", "{σ : Type*}"),
    "complementary_mergers": ("Programs", "complementary_mergers", ""),
    "unique_bad_mixing": ("Certificates", "unique_bad_mixing", ""),
    "two_choice_gap": ("Certificates", "two_choice_gap", ""),
    "long_cut_excess": ("Certificates", "long_cut_excess", ""),
    "bounded_gap": ("Certificates", "bounded_gap", ""),
    "finite_noncut_certificate": ("Certificates", "finite_noncut_certificate", ""),
    "uniform_noncut_certificate": ("Certificates", "uniform_noncut_certificate", ""),
    "coalescent_family": ("Detection", "coalescent_family", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "mixture_family": ("Detection", "mixture_family", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "switch_quartet": ("Displayed", "switch_quartet", "{V E : Type*} [Fintype V] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "displayed_split": ("Displayed", "displayed_split", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "displayed_family": ("Displayed", "displayed_family", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "comparison_witness": ("Detection", "comparison_witness", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "generic_detection": ("Detection", "generic_detection", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "fixed_detection": ("Fixed", "fixed_detection", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "reconstruct_detectable": ("Detection", "reconstruct_detectable", "{V E : Type*} {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "recover_family": ("Detection", "recover_family", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "fixed_recovery": ("Fixed", "fixed_recovery", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "binary_moment": ("Moments", "binary_moment", "{P : Type*} [Fintype P] [DecidableEq P] {ρ : ℝ} {γ : P → ℝ} {e : P}"),
    "vary_metric": ("Vary", "vary_metric", "{V E : Type*} [Fintype E] {X : Type*} {N : RootedNetwork V E X} {θ : MetricData E} {v : V}"),
    "transform_history": ("Vary", "transform_history", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ} {v : V}"),
    "linear_transfer": ("Transfer", "linear_transfer", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ}"),
    "local_symmetry": ("Transfer", "local_symmetry", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ}"),
    "local_total": ("Transfer", "local_total", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ}"),
    "local_corner": ("Transfer", "local_corner", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {ρ : V → ℝ}"),
    "vector_family": ("Transfer", "vector_family", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {ρ : V → ℝ}"),
    "local_dist": ("VectorLaw", "local_dist", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ}"),
    "local_strict": ("VectorLaw", "local_strict", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ}"),
    "local_full": ("VectorLaw", "local_full", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ}"),
    "local_unique": ("VectorLaw", "local_unique", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : V → ℝ}"),
    "integrated_expansion": ("Expansion", "integrated_expansion", "{W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Type*} [TopologicalSpace K] {f : W → K → ℝ} [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]"),
    "distribution_expansion": ("Kernel", "distribution_expansion", "{W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Type*} [TopologicalSpace K] {V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] (N : RootedNetwork V E X) {r : K → V → ℝ}"),
    "integral_cf": ("Integral", "integral_cf", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {r : K → V → ℝ} (ν : Measure K) [IsProbabilityMeasure ν]"),
    "integral_family": ("Integral", "integral_family", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {r : K → V → ℝ} (ν : Measure K) [IsProbabilityMeasure ν]"),
    "integral_law": ("Integral", "integral_law", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {θ : MetricData E} {r : K → V → ℝ} (ν : Measure K) [IsProbabilityMeasure ν]"),
    "replace_parent": ("Switching", "replace_parent", "{V E X : Type*} {N : RootedNetwork V E X} {k j : E} {D : Set E}"),
    "one_variable": ("Switching", "one_variable", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {k j : E}"),
    "switch_affine": ("Switching", "switch_affine", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {k j : E} {D : Set E}"),
    "tree_excess": ("Gain", "tree_excess", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "switch_excess": ("Gain", "switch_excess", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "balanced_gap": ("Gain", "balanced_gap", "{X : Type*} [Fintype X] [DecidableEq X]"),
    "best_margin": ("Gain", "best_margin", ""),
    "uniform_witness": ("Gain", "uniform_witness", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "mean_gap": ("Gain", "mean_gap", "{E X : Type*} [DecidableEq X]"),
    "integral_gap": ("Gain", "integral_gap", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}"),
    "cut_tail_one": ("Boundary", "cut_tail_one", ""),
    "pure_line": ("Boundary", "pure_line", "{X : Type*} [Fintype X] [DecidableEq X]"),
    "supported_cut": ("Boundary", "supported_cut", "{X : Type*} [Fintype X] [DecidableEq X] {Γ : Type*} [Fintype Γ] {dist : Γ → ℝ} {sides : Γ → Finset (Finset X)}"),
    "design_levels": ("Sample", "design_levels", "{X : Type*} [Fintype X] [DecidableEq X] {on : (m : ℕ) → Fin m → Finset X}"),
    "reject_blob": ("Sample", "reject_blob", "{V E : Type*} {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {Γ : Type*} [Fintype Γ] {dist : Γ → ℝ} {sides : Γ → Finset (Finset X)} {on : (m : ℕ) → Fin m → Finset X} {α : ℕ → ℝ}"),
    "quartet_limit": ("Sample", "quartet_limit", "{V E : Type*} {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {Γ : Type*} [Fintype Γ] {dist : Γ → ℝ} {sides : Γ → Finset (Finset X)} {on : (m : ℕ) → Fin m → Finset X} {α : ℕ → ℝ}"),
    "iid_consistency": ("Sample", "iid_consistency", "{V E : Type*} {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {Γ : Type*} [Fintype Γ] {dist : Γ → ℝ} {sides : Γ → Finset (Finset X)}"),
    "panel_factors": ("Panel", "panel_factors", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {I : Type*} [Fintype I]"),
    "panel_dist": ("Panel", "panel_dist", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {I : Type*} [Fintype I] {w : I → ℝ} {θ : MetricData E}"),
    "panel_unique": ("Panel", "panel_unique", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {I : Type*} [Fintype I] {θ : MetricData E}"),
    "panel_family": ("Panel", "panel_family", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {I : Type*} [Fintype I] {w : I → ℝ}"),
    "panel_supported": ("Panel", "panel_supported", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {I : Type*} [Fintype I] {w : I → ℝ} {θ : MetricData E}"),
    "panel_consistency": ("Panel", "panel_consistency", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {I : Type*} [Fintype I] {w : I → ℝ} {θ : MetricData E}"),
    "panel_generic": ("Panel", "panel_generic", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {I : Type*} [Fintype I] {w : I → ℝ}"),
    "panel_fixed": ("Panel", "panel_fixed", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {I : Type*} [Fintype I] {w : I → ℝ}"),
    "integral_consistency": ("Integral", "integral_consistency", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {θ : MetricData E} {r : K → V → ℝ} (ν : Measure K) [IsProbabilityMeasure ν]"),
    "integral_generic": ("Integral", "integral_generic", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {r : K → V → ℝ} (ν : Measure K) [IsProbabilityMeasure ν]"),
    "integral_fixed": ("Integral", "integral_fixed", "{V E : Type*} [Fintype V] [Fintype E] {X : Type*} [Fintype X] [DecidableEq X] {N : RootedNetwork V E X} {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {r : K → V → ℝ} (ν : Measure K) [IsProbabilityMeasure ν]"),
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
                assert imp.startswith(("Mathlib.","Tinnik.","Allman2023.","Phylogenetics.")) or imp.endswith("Defs"), imp
    heads = {}
    for key, (module, reference, section) in TARGETS.items():
        name = reference.rsplit(".", 1)[1] if "." in reference else reference
        pattern = (r"^/-- [\x60]([\w:]+)[\x60] [^\n]*? -/\ntheorem " +
                   re.escape(name) + r"\b([\s\S]*?)(?: := by| :=| where)\n")
        ((label, body),) = re.findall(pattern, sources[module], re.M)
        assert "\ntheorem " not in body, name
        if section:
            body = " " + section + "\n    " + body.strip()
        heads[key] = (label, body.replace("_hb₁", "hb₁").replace("{R : Type u}", "{R : Type*}"))
    return files, heads


def wrappers(heads, challenge):
    imports = ["Defs","NetworkDefs","UrnDefs","IntegralDefs","SampleDefs","GapDefs"] if challenge else ["Main"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open CorrelatedToB Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC Allman2023 Tinnik",
            "open Finset Filter Topology MeasureTheory", "open scoped Classical", ""]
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
