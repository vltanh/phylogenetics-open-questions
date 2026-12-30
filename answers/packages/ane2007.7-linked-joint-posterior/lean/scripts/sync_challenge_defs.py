"""Rebuild the independent Challenge, Solution, Comparator list and proof audit."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "LinkedConcordance"
PAL = ROOT / "palomar" / LIBRARY
NAMESPACE = LIBRARY + "Challenge"

# Each target gives the source module, qualified name and section variables.
TARGETS = {
    "valid_start": ("States", "valid_start", "{n m p : ℕ}"),
    "chromosome_bound": ("States", "chromosome_bound", "{n m p : ℕ} {s : State n m p}"),
    "valid_merge": ("States", "valid_merge", "{n m p : ℕ} {s : State n m p} {b c : Chromosome n m p}"),
    "valid_split": ("States", "valid_split", "{n m p : ℕ} {s : State n m p} {b : Chromosome n m p}"),
    "valid_boundary": ("States", "valid_boundary", "{n m p : ℕ} {s : State n m p}"),
    "start_records": ("Records", "start_records", "{n p : ℕ}"),
    "boundary_records": ("Records", "boundary_records", "{n m p : ℕ}"),
    "event_records": ("Records", "event_records", "{n m p : ℕ}"),
    "terminal_tree": ("Records", "terminal_tree", "{n m p : ℕ}"),
    "rank_transient": ("Systems", "rank_transient", "{V : Type*} [Fintype V] [DecidableEq V]"),
    "solution_nonneg": ("Systems", "solution_nonneg", "{V : Type*} [Fintype V] [DecidableEq V]"),
    "root_system_unique": ("Systems", "root_system_unique", ""),
    "root_remainder": ("Absorption", "root_remainder", "{V : Type*} [Fintype V] [DecidableEq V] {p : Matrix V V ℝ}"),
    "absorption_series": ("Absorption", "absorption_series", "{V : Type*} [Fintype V] [DecidableEq V] {p : Matrix V V ℝ}"),
    "parity_on_branches": ("Walsh", "parity_on_branches", ""),
    "fair_char": ("Events", "fair_char", "{n k : ℕ}"),
    "mutation_char": ("Process", "mutation_char", "{n k : ℕ}"),
    "paired_mutation": ("Pair", "paired_mutation", "{n k : ℕ}"),
    "full_mass": ("Events", "full_mass", "{V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}"),
    "spectral_formula": ("Events", "spectral_formula", "{V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}"),
    "transform_step": ("Events", "transform_step", "{V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}"),
    "flow_mass": ("Process", "flow_mass", "{n m p k : ℕ} (r : Rates m p k)"),
    "finite_budget": ("Process", "finite_budget", "{m p k : ℕ} (r : Rates m p k)"),
    "build_chain": ("Process", "build_chain", "{n m p k : ℕ} (r : Rates m p k)"),
    "build_epoch": ("Process", "build_epoch", "{n m p k : ℕ} (r : Rates m p k)"),
    "build_root": ("Process", "build_root", "{n m p k : ℕ} (r : Rates m p k)"),
    "marked_generator": ("Process", "marked_generator", "{n m p k : ℕ} (r : Rates m p k)"),
    "root_exit": ("Resolvent", "root_exit", "{V H : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}"),
    "root_nonneg": ("Resolvent", "root_nonneg", "{V H : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} [DecidableEq H]"),
    "root_transform": ("Resolvent", "root_transform", "{V H : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} [DecidableEq H]"),
    "root_mass": ("Resolvent", "root_mass", "{V H : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} [DecidableEq H]"),
    "uniformization": ("Uniformization", "uniformization", "{V : Type*} [Fintype V] [DecidableEq V]"),
    "poisson_factor": ("Integration", "poisson_factor", ""),
    "duration_action": ("Duration", "duration_action", "{V : Type*} [Fintype V] [DecidableEq V] {p : Matrix V V ℝ}"),
    "epoch_integral": ("Clock", "epoch_integral", ""),
    "integrated_action": ("Integration", "integrated_action", ""),
    "epoch_transform": ("Duration", "epoch_transform", "{V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}"),
    "epoch_mass": ("Duration", "epoch_mass", "{V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}"),
    "joint_nonneg": ("Likelihood", "joint_nonneg", "{V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H] {n k : ℕ}"),
    "joint_mass": ("Likelihood", "joint_mass", "{V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H] {n k : ℕ}"),
    "topology_support": ("Support", "topology_support", "{n m p k : ℕ}"),
    "joint_coefficients": ("Likelihood", "joint_coefficients", "{V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H] {n k : ℕ}"),
    "walsh_orthogonal": ("Walsh", "walsh_orthogonal", ""),
    "marked_fourier_inversion": ("Walsh", "marked_fourier_inversion", ""),
    "posterior_inversion": ("Walsh", "posterior_inversion", ""),
    "posterior_mass": ("Walsh", "posterior_mass", ""),
    "joint_likelihood": ("Likelihood", "joint_likelihood", "{V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H] {n k : ℕ}"),
    "joint_posterior": ("Likelihood", "joint_posterior", "{V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H] {n k : ℕ}"),
    "canonical_split": ("States", "canonical_split", "{n : ℕ}"),
    "concordance_mean": ("Estimation", "concordance_mean", ""),
    "bayes_mean": ("Estimation", "bayes_mean", ""),
    "bayes_mode": ("Estimation", "bayes_mode", ""),
    "epoch_truncation": ("Uniformization", "epoch_truncation", ""),
    "root_range": ("Precision", "root_range", "{V H : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}"),
    "score_error": ("Precision", "score_error", "{V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}"),
    "mask_count": ("Precision", "mask_count", ""),
    "inversion_error": ("Precision", "inversion_error", "{H : Type*} {n k : ℕ}"),
    "posterior_interval": ("Precision", "posterior_interval", ""),
    "initial_labels": ("Pair", "initial_labels", "{n p : ℕ}"),
    "boundary_labels": ("Pair", "boundary_labels", "{n m p : ℕ}"),
    "event_labels": ("Pair", "event_labels", "{n m p k : ℕ}"),
    "joined_persists": ("Pair", "joined_persists", "{n m p : ℕ}"),
    "pair_rate": ("Pair", "pair_rate", "{n m p k : ℕ}"),
    "constant_hazard": ("Integration", "constant_hazard", ""),
    "pair_survival": ("Hazard", "pair_survival", "{n m p k : ℕ}"),
    "clock_law": ("Clock", "clock_law", ""),
    "clock_moment_integral": ("Clock", "clock_moment_integral", ""),
    "clock_moment_order": ("Clock", "clock_moment_order", ""),
    "recover_date": ("Clock", "recover_date", ""),
    "threshold_clade": ("Clock", "threshold_clade", ""),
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
    imports = ["ErrorDefs", "PairDefs", "ForestDefs"] if challenge else [
        "Support", "Estimation", "Integration", "Precision", "Hazard"]
    out = ["module", ""]
    out += ["public import " + LIBRARY + "." + m for m in imports]
    out += ["", "set_option autoImplicit false", "", "@[expose] public section",
            "noncomputable section", "", "namespace " + NAMESPACE,
            "open LinkedConcordance",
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
