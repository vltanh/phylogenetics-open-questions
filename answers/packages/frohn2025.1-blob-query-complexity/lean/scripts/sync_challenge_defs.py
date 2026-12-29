"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "BlobQueries"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "barrier_of_meet": ("Barrier", "Network.barrier_of_meet", "{V : Type} [DecidableEq V] {G : DAG V} {S T : V → Prop}"),
    "arms_meet": ("Disjoint", "Network.arms_meet", "{α V : Type} [DecidableEq V] {N : Model α V} {u v : V} {P Q P' Q' : Finset V} {A B : Finset α}"),
    "common_controls": ("Disjoint", "Network.common_controls", "{α V : Type} [DecidableEq V] {N : Model α V} {A : Finset α} [Fintype V]"),
    "controls_split": ("Entry", "Network.controls_split", "{α V : Type} [DecidableEq V] {N : Model α V} {v : V} {A Y : Finset α} [DecidableEq α]"),
    "split_iff_common": ("Entry", "Network.split_iff_common", "{α V : Type} [DecidableEq V] [DecidableEq α]"),
    "cut_iff_anchors": ("Consensus", "Consensus.cut_iff_anchors", "{α H : Type} [DecidableEq α] {Y A : Finset α}"),
    "branches_fan": ("Hierarchy", "Consensus.branches_fan", "{α H : Type} [DecidableEq α] {F : H → Tree α} {Y A : Finset α} {r : α}"),
    "cut_as_branch": ("Hierarchy", "Consensus.cut_as_branch", "{α H : Type} [DecidableEq α] {F : H → Tree α} {Y B : Finset α} {r : α}"),
    "degree_budget": ("Hierarchy", "Consensus.degree_budget", "{α H : Type} [DecidableEq α] {Y : Finset α} {r : α}"),
    "fan_test_iff": ("Fan", "Consensus.fan_test_iff", "{α H : Type} [DecidableEq α] {F : H → Tree α} {Y i j : Finset α} {P : Finset (Finset α)} {x : α} [Policy α]"),
    "winner_spec": ("Probe", "Consensus.winner_spec", "{α H : Type} [DecidableEq α] {F : H → Tree α} {Y : Finset α} {P : Finset (Finset α)} {x : α} {O : QuartetRequest α → Answer} [Policy α]"),
    "addLeaf_spec": ("Assemble", "Consensus.addLeaf_spec", "{α H : Type} [DecidableEq α] {F : H → Tree α} {Y : Finset α} {r x : α} {O : QuartetRequest α → Answer}"),
    "reconstruct_spec": ("Reconstruct", "Consensus.reconstruct_spec", "{α H : Type} [DecidableEq α] {F : H → Tree α} {O : QuartetRequest α → Answer} [Policy α]"),
    "recover_network": ("Network", "Network.recover_network", "{α V : Type} [DecidableEq V] [DecidableEq α] [Fintype α] [Fintype V] {N : Model α V} {O : QuartetRequest α → Answer}"),
    "network_queries": ("Oracle", "Network.network_queries", "{α V : Type} [DecidableEq V] [DecidableEq α] [Fintype α] [Fintype V]"),
    "other_branch_stays": ("Fan", "Consensus.other_branch_stays", "{α H : Type} [DecidableEq α] {F : H → Tree α} {Y i j : Finset α} {P : Finset (Finset α)} {x : α}"),
    "evalOracle_replay": ("TraceReplay", "evalOracle_replay", ""),
    "oracle_failure_mass_le_product": ("WeightedReplay", "oracle_failure_mass_le_product", ""),
    "pair_cover_bound": ("LowerBound", "Consensus.pair_cover_bound", "{α : Type} [DecidableEq α]"),
    "lower_network": ("Necessary", "Network.Hard.lower_network", "{n : ℕ}"),
    "tournament_certificate": ("Tournament", "tournament_certificate", ""),
    "responsive_of_cut": ("Compression", "responsive_of_cut", ""),
    "programTournament_execution": ("Counted", "programTournament_execution", ""),
    "compressed_test_iff": ("Compression", "compressed_test_iff", ""),
    "quartetSideTests_length": ("Counted", "quartetSideTests_length", ""),
    "quartetSideTests_valid": ("Counted", "quartetSideTests_valid", ""),
    "compressed_size_contraction": ("Compression", "compressed_size_contraction", ""),
    "compressed_localStep_sound": ("Linear", "compressed_localStep_sound", ""),
    "linear_search": ("Linear", "linear_search", ""),
    "counted_linear_search": ("Counted", "counted_linear_search", ""),
    "programExpansion_budget": ("Expansion", "programExpansion_budget", ""),
    "ledger_conservation": ("Amortization", "ledger_conservation", ""),
    "quadratic_reconstruction_budget": ("Linear", "quadratic_reconstruction_budget", ""),
    "reconstruction_potential": ("Expansion", "reconstruction_potential", ""),
    "concrete_reconstruction_budget": ("Expansion", "concrete_reconstruction_budget", ""),
    "pattern": ("Inference", "Consensus.pattern", ""),
    "four_point": ("Table", "Consensus.four_point", "{α H : Type} [DecidableEq α] {Y : Finset α} {a b c d : α}"),
    "exact_table": ("Table", "Consensus.exact_table", "{α H : Type} [DecidableEq α] {F : H → Tree α}"),
    "thresholdCF_quarter_margin": ("CFDecoder", "thresholdCF_quarter_margin", ""),
    "cf_program_replay": ("CFDecoder", "cf_program_replay", ""),
    "limitProgram_queries": ("Capped", "limitProgram_queries", ""),
    "limitProgram_exact": ("Capped", "limitProgram_exact", ""),
    "limitProgram_error_on_reference_trace": ("Capped", "limitProgram_error_on_reference_trace", ""),
    "guard_bounds": ("Inference", "Consensus.guard_bounds", "{α : Type} [DecidableEq α]"),
    "guard_exact": ("Inference", "Consensus.guard_exact", "{α : Type} [DecidableEq α]"),
    "exactCF_tree": ("Inference", "Consensus.exactCF_tree", "{α H : Type} [DecidableEq α] {F : H → Tree α}"),
    "bounded_average_two_sided": ("Concentration", "bounded_average_two_sided", ""),
    "cf_uniform_concentration": ("Concentration", "cf_uniform_concentration", ""),
    "cf_reconstruction_failure_bound": ("StatisticalReconstruction", "cf_reconstruction_failure_bound", ""),
    "cf_reconstruction_quadratic_failure_bound": ("StatisticalReconstruction", "cf_reconstruction_quadratic_failure_bound", ""),
    "cf_capped_reconstruction_bound": ("StatisticalReconstruction", "cf_capped_reconstruction_bound", ""),
    "sample_bound": ("Sample", "Consensus.sample_bound", "{α H : Type} [DecidableEq α] {F : H → Tree α} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : QuartetRequest α → ConcordanceFactors} {r s : α} {xs : List α} {M : ℕ} {X : QuartetRequest α → Fin 3 → Fin M → Ω → ℝ}"),
    "empirical_tree": ("Sample", "Consensus.empirical_tree", "{α H : Type} [DecidableEq α] {F : H → Tree α} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : QuartetRequest α → ConcordanceFactors} {r s : α} {xs : List α} {M : ℕ} {X : QuartetRequest α → Fin 3 → Fin M → Ω → ℝ}"),
    "empirical_network": ("Biological", "Network.empirical_network", "{α V : Type} [DecidableEq V] [DecidableEq α] [Fintype α] [Fintype V] {N : Model α V} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]"),
    "consistent": ("Sample", "Consensus.consistent", "{α H : Type} [DecidableEq α] {F : H → Tree α} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : QuartetRequest α → ConcordanceFactors} {r s : α} {xs : List α}"),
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
        pattern = (r"^/-- [\x60]([\w:]+)[\x60] [^\n]*? -/\ntheorem " +
                   re.escape(name) + r"\b([\s\S]*?)(?: := by| :=| where)\n")
        ((label, body),) = re.findall(pattern, sources[module], re.M)
        assert "\ntheorem " not in body, name
        if section:
            body = " " + section + "\n    " + body.strip()
        heads[key] = (label, body.replace('Tree α', 'Consensus.Tree α').replace('sides univ', 'sides Finset.univ'))
    return files, heads


def wrappers(heads, challenge):
    imports = ["ExpansionDefs", "AdversaryDefs", "CappedDefs", "DoubleDefs", "OracleDefs", "SampleDefs", "TableDefs"]
    imports = imports if challenge else ["Biological", "Necessary", "Expansion", "WeightedReplay",
                                         "StatisticalReconstruction"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open BlobQueries BlobQueries.Consensus BlobQueries.Network BlobQueries.Network.Hard MeasureTheory ProbabilityTheory Filter",
            "open scoped BigOperators NNReal Topology", ""]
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
