"""Synchronize the challenge, proof wrappers, Comparator targets and module audit."""
import argparse
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
library = "SpectralRecovery"
directory = root / "palomar" / library
namespace = library + "Challenge"
targets = {
    "split_kernel_total": "",
    "merge_kernel_total": "",
    "split_mask_is_identity": "",
    "merge_mask_is_identity": "",
    "evolved_invariants": "",
    "evolved_hybrid_diagonals": "",
    "persistent_diagonal": "",
    "records_from_reachable_births_valid": "",
    "density_from_actual_histories": "",
    "evolved": "{E : Type*} [Fintype E] (G : Dated E)",
    "persists": "{E : Type*} [Fintype E] (G : Dated E)",
    "hazard_density": "{E : Type*} [Fintype E] (G : Dated E)",
    "probability": "{E : Type*} [Fintype E] (G : Dated E)",
    "finite_power_coefficients_unique": "",
    "finite_exp_coefficients_unique_fintype": "",
    "jc_pair_match_marginal": "",
    "linked_score_moment": "",
    "conditional_laplace_sample": "",
    "pattern_score_bound": "",
    "mask_moments": "{f : ℝ → ℝ} {ν : ℝ}",
    "edge_sample_integral_formula": "",
    "edge_power_integral": "",
    "profile_power_integral": "{ι : Type*} [Fintype ι]",
    "continuous_moments": "{f : ℝ → ℝ} {ν : ℝ}",
    "clock_moment_unique": "{f : ℝ → ℝ} {ν : ℝ}",
    "all_samples_profile": "{ι κ : Type*} [Fintype ι] [Fintype κ] {ν : ℝ}",
    "time_iff_spectrum": "{ι κ : Type*} [Fintype ι] [Fintype κ]",
    "same_rates": "{E F : Type*} [Fintype E] [Fintype F]",
    "separated_profiles_identifiable": "",
    "model_derived_profiles_identifiable": "",
    "tracked_identification": "{ι κ : Type*} [Fintype ι] [Fintype κ]",
    "recovered_incidence": "",
    "boundary_mass_from_amplitude": "",
    "diagonal_ratio_inverse": "",
    "pair_inheritance_injective": "",
    "decode_iff": "{E : Type*} [Fintype E] (G : Dated E)",
    "time_identification": "{E F : Type*} [Fintype E] [Fintype F] (G : Dated E)",
    "leafwise_geometry_assembly": "",
    "at_most_three_rate_jump_detected": "",
    "full_support": "{E : Type*} [Fintype E] (G : Dated E)",
    "split_jump": "{E : Type*} [Fintype E] (G : Dated E)",
    "join_jump": "{E : Type*} [Fintype E] (G : Dated E)",
    "hybrid_detection": "{E : Type*} [Fintype E] (G : Dated E)",
    "merge_detection": "{E : Type*} [Fintype E] (G : Dated E)",
    "same_size": "{E F : Type*} [Fintype E] [Fintype F] (G : Dated E)",
    "same_records": "{E : Type*} [Fintype E] (G H : Dated E)",
    "finite_fiber": "{F : Type*} [Fintype F]",
    "clearing_identity": "",
    "factors_zero_of_prefix": "",
    "bounded_endpoint_zero": "",
    "finite_profile_laplace_extension": "",
    "grouped_determination": "",
    "fixed_mask_profile": "{ι κ : Type*} [Fintype ι] [Fintype κ]",
    "masks_iff_spectrum": "{ι κ : Type*} [Fintype ι] [Fintype κ]",
    "block_identification": "{E F : Type*} [Fintype E] [Fintype F] (G : Dated E)",
    "mask_event_ages": "{E F : Type*} [Fintype E] [Fintype F] (G : Dated E)",
    "rescaled_edge_sample": "",
    "scale_mask": "{E : Type*} [Fintype E] (G : Dated E) {ν : ℝ}",
    "unknown_clock": "{E F : Type*} [Fintype E] [Fintype F] (G : Dated E)",
    "cross_profile": "",
    "first_contact": "{E F : Type*} [Fintype E] [Fintype F]",
    "birth_embedding": "{E F : Type*} [Fintype E] [Fintype F] (G : Dated E) (H : Dated F)",
    "minimal_identification": "{E F : Type*} [Fintype E] [Fintype F] (G : Dated E) (H : Dated F)",
    "mixing_identification": "{E F : Type*} [Fintype E] [Fintype F] (G : Dated E) (H : Dated F)",
    "mixing_block": "{E F : Type*} [Fintype E] [Fintype F] (G : Dated E) (H : Dated F)",
    "witnesses": "",
    "common_collapse": "{X : Type*}",
    "common_examples": "{X : Type*}",
    "pulse_all_samples": "",
    "graph_checks": "",
    "pair_indistinguishable": "",
    "triple_distinguishable": "",
    "triple_contrast": "{Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]",
    "linked_triple": "{Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]",
    "rate_drop": "",
    "path_expansion": "{P : Finset ℝ} {f : ℝ → ℝ}",
    "axis_fractions": "{X R : Finset ℝ}",
    "axis_identification": "{X Y R S : Finset ℝ} {f g : Sequence}",
    "grid_identification": "{ι : Type*} [Fintype ι]",
    "scores_iff_law": "{ι Ω Ψ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ψ]",
    "joint_identification": "{ι Ω Ψ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ψ]",
    "site_score": "",
    "mode_calendar": "",
    "term_formula": "",
    "one_site": "",
    "box_coefficients": "{ι R S : Type*} [Fintype ι] [Fintype R] [Fintype S]",
    "power_coefficients": "{ι R S : Type*} [Fintype ι] [Fintype R] [Fintype S]",
    "waiting_product": "",
    "common_path": "{ι R S : Type} [Fintype ι] [Fintype R] [Fintype S]",
    "packet_sizes": "",
    "adjacent_sizes": "",
    "packet_order": "{P E : Type} [Fintype P] [Fintype E]",
    "load_classes": "{P F : Type} [Fintype P] [LinearOrder P] {n : ℕ} (B : Batch P)",
    "slope_load": "{P E F : Type} [Fintype P] [LinearOrder P] (B : Batch P)",
    "selected_placements": "{E F I P : Type} [Fintype P] [LinearOrder P] [Fintype E]"
                           " {G : Layers E} {C : Cover G I} {n : I → ℕ} (A : Plan C n P) (H : Layers F)",
    "trial_coefficient": "{E F I P : Type} [Fintype P] [LinearOrder P] [Fintype E] [Fintype I] [Fintype F]"
                         " {G : Layers E} {C : Cover G I} {n : I → ℕ} (A : Plan C n P) (H : Layers F)",
    "observed_trials": "{E F I P : Type} [Fintype P] [LinearOrder P] [Fintype E] [Fintype I] [Fintype F]"
                       " {G : Layers E} {C : Cover G I} {n : I → ℕ} (A : Plan C n P) (H : Layers F)",
    "matched_transitions": "{E F I : Type} [Fintype E] [Fintype F] [Fintype I]"
                           " {G : Layers E} (C : Cover G I) (H : Layers F)",
    "recover_layers": "{E F I J : Type} [Fintype E] [Fintype F]",
    "sequence_curves": "{ι J Ω Ψ : Type} [Fintype ι] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ψ]",
    "sequence_layers": "{ι J Ω Ψ E F I : Type} [Fintype ι] [Fintype J] [MeasurableSpace Ω]"
                       " [MeasurableSpace Ψ] [Fintype E] [Fintype F]",
}
files = sorted((root / library).glob("*.lean"))
heads = {}
references = {}
contexts = {}
module_names = {
    "Kernel": "Kernel", "History": "History", "Hybrid": "Hybrid",
    "SequenceLaplace": "Sequence", "SequenceRecurrence": "Sequence",
    "SequenceObservation": "Sequence", "Funnels": "Funnel", "Witness": "Funnel",
    "Run": "Dated", "Balance": "Dated", "Boundaries": "Dated", "Clock": "Dated",
    "Tensor": "Packets", "JointLayers": "Packets", "CommonPath": "Packets", "Packing": "Packets",
    "Loads": "Packets.Batch", "Placement": "Packets.Plan", "Trials": "Packets.Plan",
    "Transition": "Packets.Cover", "Layers": "Packets",
    "Minimal": "Dated", "Rigidity": "Dated",
    "Switch": "Switch", "SiteGraph": "Switch", "Signal": "Switch",
    "Paths": "Marked", "Windows": "Marked", "Joint": "Marked", "Axes": "Marked",
    "Identification": "Dated", "Mixing": "Dated", "Detection": "Dated", "FiniteFiber": "Dated",
}



def arguments(body):
    """Read positional arguments from the result's outer binders."""
    s = body.strip()
    names = []
    while s[0] in '({[':
        closing = {'(': ')', '{': '}', '[': ']'}[s[0]]
        depth = 1
        for end in range(1, len(s)):
            depth += (s[end] == s[0]) - (s[end] == closing)
            if not depth:
                break
        if s[0] == '(':
            names.extend(s[1:end].split(':')[0].split())
        s = s[end+1:].strip()
    assert s.startswith(':'), s
    return ' '.join(names)


for p in files:
    source = p.read_text()
    pattern = r"^/-- `(.+?)` [\s\S]*? -/\ntheorem (\w+)([\s\S]*?) := by\n"
    for label, name, body in re.findall(pattern, source, re.M):
        assert name not in heads, name
        prefix = targets[name]
        if prefix:
            body = " " + prefix + ("\n    " if len(prefix) > 12 else " ") + body.strip()
        heads[name] = "theorem " + name + body + " := by\n  "
        owner = "Dated" if name == "same_size" else module_names.get(p.stem, "")
        references[name] = ".".join(k for k in (library,owner,name) if k)
        contexts[name] = p.stem in {"Kernel", "History"}
assert heads.keys() == targets.keys()
for p in files + [root / (library + ".lean")]:
    assert not re.search(r"^\s*(axiom|constant)\b|\b(sorry|admit|native_decide)\b",
                         p.read_text(), re.M), p
definitions = {"Parameters", "Funnel", "MarkedData", "SiteData", "Reading"}
seen = set()
while definitions - seen:
    stem = next(iter(definitions - seen))
    seen.add(stem)
    text = (root / library / (stem + ".lean")).read_text()
    assert not re.search(r"^/-- `", text, re.M)
    for n in re.findall(r"^(?:public )?import (\S+)", text, re.M):
        if n.startswith(library + "."):
            definitions.add(n.split(".")[-1])
        else:
            assert n == "Mathlib", n
config = {
    "challenge_module": library + ".Challenge",
    "solution_module": library + ".Solution",
    "theorem_names": [namespace + "." + n for n in targets],
    "definition_names": [],
    "enable_nanoda": True,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}
audit = (root / "scripts" / "Audit.template.txt").read_text()
imports = ["import all " + library + "." + p.stem for p in files]
imports.append("import all " + library)
imports.append("import all " + config["solution_module"])
audit = audit.replace("__IMPORTS__", "\n".join(imports))
audit = audit.replace("__PAPER_RESULTS__", "  [" + ",\n   ".join(
    '("' + n + '", ``' + references[n] + ")" for n in targets) + "]")
audit = audit.replace("__SOLUTION_RESULTS__", "  [" + ",\n   ".join(
    "``" + n for n in config["theorem_names"]) + "]")


def wrappers(challenge):
    imports = ("public import SpectralRecovery.Parameters\npublic import SpectralRecovery.Funnel\n"
               "public import SpectralRecovery.MarkedData\npublic import SpectralRecovery.SiteData\n"
               "public import SpectralRecovery.Reading"
               if challenge else "public import SpectralRecovery")
    header = f"""module

{imports}

set_option autoImplicit false

@[expose] public section
"""
    header += f"""
namespace {namespace}
open SpectralRecovery SpectralRecovery.Kernel SpectralRecovery.History SpectralRecovery.Hybrid
open SpectralRecovery.Sequence SpectralRecovery.Marked MeasureTheory
open scoped Classical
"""
    body = []
    for n in targets:
        args = arguments(heads[n].removeprefix('theorem ' + n))
        proof = "sorry" if challenge else f"exact {references[n]} {args}".rstrip()
        statement = heads[n] + proof
        if contexts[n]:
            statement = ("section\nvariable {E : Type*} [Fintype E] [DecidableEq E]\n" +
                         statement + "\nend")
        if references[n].split(".")[1] in {"Funnel", "Switch"}:
            statement = ("section\nopen " + references[n].rsplit(".", 1)[0] + "\n" +
                         statement + "\nend")
        if references[n].split(".")[1] == "Packets":
            statement = "section\nopen Finset SpectralRecovery.Packets\n" + statement + "\nend"
        body.append(statement)
    return header + "\n" + "\n\n".join(body) + "\n\nend " + namespace + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    opts = parser.parse_args()
    for path, content in {
        directory / "Challenge.lean": wrappers(True),
        directory / "Solution.lean": wrappers(False),
        directory / "comparator.json": json.dumps(config, indent=2) + "\n",
        root / "scripts" / "Audit.lean": audit,
    }.items():
        if opts.check:
            assert path.read_text() == content, path
        else:
            path.write_text(content)


if __name__ == "__main__":
    main()
