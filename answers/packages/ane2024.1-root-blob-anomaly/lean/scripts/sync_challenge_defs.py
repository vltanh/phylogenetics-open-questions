"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "RootBlob"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "route_preserves_good": ("ProcessMove", "Process.Good.route", "{E : Type*} [Fintype E] {K : Kernel E} {S : ℝ} {M : E → Weights E}"),
    "resolve_estimates": ("ProcessWait", "Process.resolve_estimates", "DK"),
    "wait_preserves_good": ("ProcessWait", "Process.Good.wait", "DK"),
    "good": ("ProcessPlan", "Process.Plan.good", "D"),
    "quartet_energy_identity": ("QuartetAverage", "quartet_energy_identity", "{α : Type*} [Fintype α]"),
    "separation": ("ProcessPlan", "Process.Plan.separation", "DG"),
    "equality_criterion": ("ProcessPlan", "Process.Plan.equality_criterion", "DG"),
    "first_eq_wait": ("ProcessRaw", "Process.first_eq_wait", "{E : Type*} [DecidableEq E]"),
    "raw_eq": ("ProcessRaw", "Process.Network.raw_eq", "W"),
    "integrable_contrast": ("ProcessNetwork", "Process.Network.integrable_contrast", "N"),
    "matching_bounds": ("ProcessNetwork", "Process.Network.matching_bounds", "N"),
    "matching_interval": ("ProcessNetwork", "Process.Network.matching_interval", "N"),
    "matching_criterion": ("ProcessNetwork", "Process.Network.matching_criterion", "N"),
    "discordant": ("ProcessEdge", "Process.Network.discordant", "N"),
    "switching_criterion": ("ProcessSignal", "Process.Network.switching_criterion", "N"),
    "stemmed_bounds": ("ProcessEdge", "Process.Network.stemmed_bounds", "N"),
    "effective_bounds": ("ProcessEdge", "Process.Network.effective_bounds", "N"),
    "effective_stemmed": ("ProcessEdge", "Process.Network.effective_stemmed", "N"),
    "decomposition": ("Peel", "Process.Peel.decomposition", ""),
    "positive_iff": ("Peel", "Process.Peel.positive_iff", ""),
    "missing_minimal": ("Peel", "Process.Peel.missing_minimal", ""),
    "anomaly_requires_cycle": ("Peel", "Process.Reductions.anomaly_requires_cycle", "{A : Type*} (r : Reductions A)"),
    "funnel": ("ProcessFunnel", "Process.Plan.funnel", "DG"),
    "allocationCF_eq_starCF": ("Star", "allocationCF_eq_starCF", "I"),
    "star_allocation": ("ProcessStar", "Process.star_allocation", "DG"),
    "funnel_star": ("ProcessStar", "Process.funnel_star", "DG"),
    "certificate_identity": ("Star", "certificate_identity", "I"),
    "allocationCF_nonanomalous": ("Star", "allocationCF_nonanomalous", "I"),
    "starCF_lower_bound": ("Star", "starCF_lower_bound", "I"),
    "starCF_strict": ("Star", "starCF_strict", "I"),
    "identical_exits": ("Star", "identical_exits", "I"),
    "mixture_nonanomalous": ("Star", "mixture_nonanomalous", ""),
    "coupling_monotone": ("Star", "coupling_monotone", ""),
    "single_edge_average": ("ProcessStar", "Process.single_edge_average", "D"),
    "quartet_laws": ("TreeLaws", "BinaryTree.quartet_laws", ""),
    "quartet_psd": ("TreePSD", "BinaryTree.quartet_psd", ""),
    "quartet_slice_positive": ("Certificates", "quartet_slice_positive", ""),
    "quartet_energy": ("Certificates", "quartet_energy", ""),
    "paired_sampling_bound": ("QuartetAverage", "paired_sampling_bound", "{α : Type*} [Fintype α]"),
    "paired_sampling": ("Certificates", "paired_sampling", ""),
    "finite_sampling_identity": ("Sampling", "finite_sampling_identity", ""),
    "projective_finite_bound": ("Sampling", "projective_finite_bound", ""),
    "two_population_matching_bound": ("GenealogyModel", "two_population_matching_bound", ""),
    "genealogy_stem_bound": ("GenealogyModel", "genealogy_stem_bound", ""),
    "genealogy_stem_strict": ("GenealogyModel", "genealogy_stem_strict", ""),
    "matching_dominates_equal_alternatives": ("GenealogyModel", "matching_dominates_equal_alternatives", ""),
    "pair_clock_restriction": ("Certificates", "pair_clock_restriction", ""),
    "conditional_parental_routing": ("Certificates", "conditional_parental_routing", ""),
    "finite_latent_parental_routing": ("Certificates", "finite_latent_parental_routing", ""),
    "finite_clock_histories": ("Certificates", "finite_clock_histories", ""),
    "clockProbability_pruning": ("ClockMixture", "Coalescent.clockProbability_pruning", ""),
    "clockProbability_le_one": ("ClockMixture", "Coalescent.clockProbability_le_one", ""),
    "finite_clock_probability_pruning": ("Certificates", "finite_clock_probability_pruning", ""),
    "poissonClockWeight_hasSum": ("ClockMixture", "Coalescent.poissonClockWeight_hasSum", ""),
    "poisson_clock_weights": ("Certificates", "poisson_clock_weights", ""),
    "poissonClockProbability_summable": ("ClockMixture", "Coalescent.poissonClockProbability_summable", ""),
    "poisson_clock_probability": ("Certificates", "poisson_clock_probability", ""),
    "poissonClockProbability_pruning": ("ClockMixture", "Coalescent.poissonClockProbability_pruning", ""),
    "poisson_clock_pruning": ("Certificates", "poisson_clock_pruning", ""),
    "capacity_independent": ("ClockCapacity", "Coalescent.capacity_independent", "{α : Type}"),
    "poisson_pruning_any_capacity": ("ClockCapacity", "Coalescent.poisson_pruning_any_capacity", "{α : Type}"),
}
E = "{E : Type*} [Fintype E] [DecidableEq E]"
NETWORK = E + " {Ω : Type*} [MeasurableSpace Ω]\n    (N : Network E Ω)"
SECTIONS = {
    "D": E,
    "DK": E + " {K : Kernel E} {S : ℝ}",
    "DG": E + " {g d : Weights E}",
    "W": NETWORK + " (ω : Ω)",
    "N": NETWORK + " (μ : Measure Ω) [IsProbabilityMeasure μ]",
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
                assert imp.startswith("Mathlib.") or imp.endswith("Defs") or imp == "Std", imp
    heads = {}
    for key, (module, reference, section) in TARGETS.items():
        name = reference.rsplit(".", 1)[1] if "." in reference else reference
        if reference.startswith("Process.Good."):
            name = reference.removeprefix("Process.")
        pattern = (r"^/-- [\x60]([\w:]+)[\x60] [^\n]*? -/\ntheorem " +
                   re.escape(name) + r"\b([\s\S]*?)(?: := by| :=| where)\n")
        ((label, body),) = re.findall(pattern, sources[module], re.M)
        assert "\ntheorem " not in body, name
        if module in ("ClockCapacity", "ClockMixture"):
            body = body.replace("(Tree α)", "(Coalescent.Tree α)")
        if name in ("quartet_laws", "quartet_psd"):
            body = body.replace("(quartet T)", "(BinaryTree.quartet T)")
        if section not in ("", "I"):
            body = " " + SECTIONS.get(section, section) + "\n    " + body.strip()
        heads[key] = (label, body)
    return files, heads


def wrappers(heads, challenge):
    imports = ["GenealogyDefs", "ClockMixtureDefs", "RoutingDefs", "PeelDefs", "StarDefs"]
    imports = imports if challenge else ["Certificates", "ProcessStar", "ProcessSignal", "Peel"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open RootBlob RootBlob.Coalescent RootBlob.Process RootBlob.Process.Network MeasureTheory",
            "open scoped BigOperators", ""]
    for name, (_, body) in heads.items():
        _, reference, section = TARGETS[name]
        proof = "sorry" if challenge else f"exact {LIBRARY}.{reference} {arguments(body)}".rstrip()
        theorem = "theorem " + name + body + " := by\n  " + proof
        if section == "I":
            theorem = "section\nvariable {ι : Type*} [Fintype ι]\n" + theorem + "\nend"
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
