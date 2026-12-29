"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "AnomalyScore"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "centered_square_gap": ("Algebra", "centered_square_gap", ""),
    "centered_square_universal": ("Algebra", "centered_square_universal", ""),
    "quadratic_characterization": ("Algebra", "quadratic_characterization", ""),
    "winning_sides": ("Signal", "winning_sides", ""),
    "winning_iff": ("Signal", "winning_iff", "{X : Type*} [Fintype X] [DecidableEq X]"),
    "strict_cut": ("Signal", "strict_cut", "{X : Type*} [Fintype X] [DecidableEq X]"),
    "induced_winner": ("Signal", "induced_winner", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X}"),
    "candidate_eq": ("Cluster", "candidate_eq", "{X : Type*} [Fintype X] [DecidableEq X] {r : X} {b : Votes X} {A : Finset X}"),
    "mem_clusters": ("Cluster", "mem_clusters", "{X : Type*} [Fintype X] [DecidableEq X] {r : X} {b : Votes X} {A : Finset X}"),
    "clusters_tree": ("Cluster", "clusters_tree", "{X : Type*} [Fintype X] [DecidableEq X] {b : Votes X}"),
    "scan_tree": ("Cluster", "scan_tree", "{X : Type*} [Fintype X] [DecidableEq X] {b : Votes X}"),
    "scan_resolves": ("Voting", "scan_resolves", "{X : Type*} [Fintype X] [DecidableEq X] {S : QuartetTree X → Prop} {T : Finset (Finset X)}"),
    "start_resolves": ("Voting", "start_resolves", "{X : Type*} [Fintype X] [DecidableEq X] {T : Finset (Finset X)}"),
    "binary_extension": ("Voting", "binary_extension", "{X : Type*} [Fintype X] [DecidableEq X] {T : Finset (Finset X)}"),
    "count_start_eq": ("Integer", "count_start_eq", "{X : Type*} [Fintype X] [DecidableEq X]"),
    "exact_scan": ("Exact", "exact_scan", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {S : QuartetTree X → Prop}"),
    "fit_eq": ("Exact", "fit_eq", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X}"),
    "graft_isTreeMetric": ("Metric", "graft_isTreeMetric", "{A B : Type*}"),
    "graft_sum_identity": ("Graft", "graft_sum_identity", "{A B : Type*} [Fintype A] [Fintype B]"),
    "exists_graft_ge_gain": ("Graft", "exists_graft_ge_gain", "{A B : Type*} [Fintype A] [Fintype B]"),
    "optimizer_contains_bridge": ("Graft", "optimizer_contains_bridge", "{A B : Type*} [Fintype A] [Fintype B]"),
    "approximate_optimizer_deficit": ("Graft", "approximate_optimizer_deficit", "{A B : Type*} [Fintype A] [Fintype B]"),
    "first_hit_completion": ("Algebra", "first_hit_completion", ""),
    "exists_optimal": ("Signal", "exists_optimal", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X}"),
    "square_optimal": ("Signal", "square_optimal", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X}"),
    "discount_invariant": ("Penalty", "discount_invariant", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {w : QuartetTree X → ℝ}"),
    "discount_score": ("Penalty", "discount_score", "{X : Type*} [Fintype X] [DecidableEq X]"),
    "penalty": ("Penalty", "penalty", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {T : Finset (Finset X)} {w : QuartetTree X → ℝ} {δ : ℝ}"),
    "support_error": ("Robust", "support_error", "{X : Type*} [Fintype X] [DecidableEq X] {T : Finset (Finset X)} {w w' : QuartetTree X → ℝ} {ε : ℝ}"),
    "near_resolves": ("Robust", "near_resolves", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {T : Finset (Finset X)} {w p : QuartetTree X → ℝ} {γ η ε : ℝ}"),
    "centered_square_lipschitz": ("Algebra", "centered_square_lipschitz", ""),
    "unbiased_integer_identity": ("Algebra", "unbiased_integer_identity", ""),
    "unbiased_plugin_difference": ("Algebra", "unbiased_plugin_difference", ""),
    "ordered_pair_count_identity": ("Algebra", "ordered_pair_count_identity", ""),
    "independent_pair_kernel": ("Algebra", "independent_pair_kernel", ""),
    "unbiased_error": ("Robust", "unbiased_error", "{X : Type*} [Fintype X] [DecidableEq X]"),
    "one_sided_iid": ("Tail", "one_sided_iid", "{Γ : Type*} [Fintype Γ] {dist : Γ → ℝ}"),
    "crossing_tail": ("Sampling", "crossing_tail", "{X : Type*} [Fintype X] [DecidableEq X] {dist : BinaryGeneTree X → ℝ} {m : ℕ}"),
    "stable_start": ("Margin", "stable_start", "{X : Type*} [Fintype X] [DecidableEq X] {r : X} {T : Finset (Finset X)} {p x : QuartetTree X → ℝ}"),
    "plugin_normalized": ("Sampling", "plugin_normalized", "{X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}"),
    "risk_estimate": ("Sampling", "risk_estimate", "{X : Type*} [Fintype X] [DecidableEq X] {dist : BinaryGeneTree X → ℝ} {m : ℕ}"),
    "empirical_bound": ("Start", "empirical_bound", "{X : Type*} [Fintype X] [DecidableEq X] {dist : BinaryGeneTree X → ℝ} {r : X} {T : Finset (Finset X)}"),
    "start_consistency": ("Start", "start_consistency", "{X : Type*} [Fintype X] [DecidableEq X] {dist : BinaryGeneTree X → ℝ} {r : X} {T : Finset (Finset X)}"),
    "all_coordinates": ("Global", "all_coordinates", "{X : Type*} [Fintype X] [DecidableEq X] {dist : BinaryGeneTree X → ℝ} {m : ℕ} {ε : ℝ}"),
    "global_bound": ("Global", "global_bound", "{X : Type*} [Fintype X] [DecidableEq X] {dist : BinaryGeneTree X → ℝ} {m : ℕ} {ε : ℝ}"),
    "all_starts": ("Optimal", "all_starts", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {dist : BinaryGeneTree X → ℝ}"),
    "tests_consistency": ("Pipeline", "tests_consistency", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {dist : BinaryGeneTree X → ℝ}"),
    "scan_pipeline": ("Pipeline", "scan_pipeline", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {dist : BinaryGeneTree X → ℝ}"),
    "pipeline": ("Pipeline", "pipeline", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} {N : RootedNetwork V E X} {dist : BinaryGeneTree X → ℝ}"),
    "pointwise": ("Coalescent", "pointwise", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] [Nonempty X] {N : RootedNetwork V E X} {θ : MetricData E} {ρ : ℝ}"),
    "generic_pipeline": ("Coalescent", "generic_pipeline", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] [Nonempty X]"),
    "infer_network": ("Coalescent", "infer_network", "{X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] [Nonempty X]"),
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
                assert imp in {"Mathlib", "Ectoblob.Discussion.Variants", "Ectoblob.Resolving.Observations"} or imp.endswith("Defs"), imp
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
    imports = ["EventDefs", "RiskDefs", "IntegerDefs"] if challenge else ["Main"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open AnomalyScore Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests",
            "open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening",
            "open Finset Filter Topology", "open scoped Classical", ""]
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
