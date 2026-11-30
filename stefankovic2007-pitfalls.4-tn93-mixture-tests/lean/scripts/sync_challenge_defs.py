#!/usr/bin/env python3
"""Generate or check the independent Palomar Challenge and Solution.

The Challenge imports only Mathlib. It receives verbatim copies of the
definition modules, with their imports removed, and the library's exact theorem
signatures. Its intentional holes belong only to the challenge environment.
The Solution imports the proved library and gives the identical signatures.
Run with --check for a read-only byte-for-byte packaging check; no Lean is run.
"""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / "TN93Mixture"
DEST = ROOT / "palomar" / "TN93Mixture"
DEFINITIONS = ["Defs"]
# Module, declaration, explicit arguments used by the solution forwarding proof.
THEOREMS = [('Kernel', 'kernel_row_sum', 'hπ e i'), ('Kernel', 'kernel_nonnegative', 'hπ he i j'), ('Kernel', 'detailed_balance', 'e i j'), ('Kernel', 'stationary_kernel', 'hπ e j'), ('Kernel', 'tn93_edge_admissible', 'hπ αR αY β t hαR hαY hβ ht'), ('Kernel', 'tn93_edge_strict', 'hπ αR αY β t hαR hαY hβ ht'), ('Kernel', 'eigen_u', 'hπ e i'), ('Kernel', 'eigen_v', 'hπ e i'), ('Kernel', 'disjoint_uv', 'π i'), ('Kernel', 'internal_moment', 'hπ b'), ('Quartet', 'expectation_factor', 'π e b q w'), ('Quartet', 'quartet_score_exact', 'hπ e b q t'), ('Quartet', 'resolvingFactor_pos_of_conditions', 'hπ e b q hpend hb'), ('Quartet', 'quartet_probability_nonnegative', 'hπ e b he hb q p'), ('Quartet', 'quartet_probability_sum_one', 'hπ e b q'), ('Quartet', 'quartet_leaf_marginal', 'hπ e b q l s'), ('Mixture', 'finite_mixture_score_exact', 'hπ w e b q t'), ('Mixture', 'mixture_probability_nonnegative', 'hπ w hw e b he hb q p'), ('Mixture', 'mixture_probability_sum_one', 'hπ w hw e b q'), ('Mixture', 'mixture_leaf_marginal', 'hπ w hw e b q l s'), ('Mixture', 'mixture_pooled_stationary', 'hπ w hw e b q'), ('Mixture', 'mixture_detects_of_conditions', 'hπ w hw e b q he hb'), ('Mixture', 'mixture_detects', 'hπ w hw e b he hb q'), ('Mixture', 'mixture_stationary_identifiable', 'hπ hρ w hw z hz e b f c q t heq'), ('Mixture', 'mixture_topology_identifiable_of_conditions', 'hπ hρ w hw z hz e b f c q t he hb hf hc heq'), ('Mixture', 'mixture_topology_identifiable', 'hπ hρ w hw z hz e b f c he hb hf hc q t heq'), ('Mixture', 'score_margin_stability', 'S E q Δ hΔ hq hzero herr'), ('Stability', 'score_tendsto', 'hπ hP hne q'), ('Stability', 'pooled_stationary_tendsto', 'hP s'), ('Stability', 'smoothed_stationary_tendsto', 'hP hε s'), ('Stability', 'plugin_score_tendsto', 'hP hne q'), ('Stability', 'score_eventual_argmax', 'q hpos hzero hconv'), ('Stability', 'mixture_empirical_eventually', 'hπ w hw e b he hb q Pn εn hP hε')]

def signature(module, name):
    source = (LIB / (module + ".lean")).read_text()
    match = re.search(r"^theorem " + re.escape(name) + r"(?=\s).*? := by", source, re.M | re.S)
    if not match:
        raise ValueError(f"Missing declaration: {module}.{name}")
    return match.group(0)[:-len(" := by")]


def artifacts():
    common = "noncomputable section\nopen scoped BigOperators\nopen Filter Topology\nopen TN93Mixture\n\nnamespace TN93MixtureChallenge\n\n"
    challenge = "import Mathlib\n\n/- Independent statement environment; deliberate challenge holes only. -/\n\n"
    for module in DEFINITIONS:
        source = (LIB / (module + ".lean")).read_text()
        body = "\n".join(line for line in source.splitlines() if not line.startswith("import ")).lstrip("\n")
        challenge += f"-- BEGIN COPY {module}.lean\n{body}\n-- END COPY {module}.lean\n\n"
    challenge += common
    solution = "import TN93Mixture.Main\n\n" + common
    for module, name, args in THEOREMS:
        statement = signature(module, name)
        challenge += statement + " := by\n  sorry\n\n"
        solution += statement + " := by\n  exact TN93Mixture." + name + (" " + args if args else "") + "\n\n"
    challenge += "end TN93MixtureChallenge\n"
    solution += "end TN93MixtureChallenge\n"
    comparator = {
        "challenge_module": "TN93Mixture.Challenge",
        "solution_module": "TN93Mixture.Solution",
        "theorem_names": ["TN93MixtureChallenge." + name for _, name, _ in THEOREMS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import TN93Mixture.Main\n\n-- Run after compilation to inspect actual kernel axiom dependencies.\n"
    audit += "\n".join("#print axioms TN93Mixture." + name for _, name, _ in THEOREMS) + "\n"
    return {
        DEST / "Challenge.lean": challenge,
        DEST / "Solution.lean": solution,
        DEST / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        ROOT / "scripts" / "Audit.lean": audit,
    }


def main():
    if sys.argv[1:] not in ([], ["--check"]):
        raise SystemExit("Usage: sync_challenge_defs.py [--check]")
    check = sys.argv[1:] == ["--check"]
    generated = artifacts()
    for path, expected in generated.items():
        if check:
            if not path.exists() or path.read_text() != expected:
                raise SystemExit(f"Stale generated file: {path.relative_to(ROOT)}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    # Source scan is deliberately distinguished from kernel axiom checking.
    scan = list(LIB.glob("*.lean")) + [DEST / "Solution.lean"]
    for path in scan:
        if re.search(r"\b(?:sorry|admit|axiom|unsafe)\b", path.read_text()):
            raise SystemExit(f"Unreviewed proof token in {path.relative_to(ROOT)}")
    print(f"{'Checked' if check else 'Generated'} shared definition copies, {len(THEOREMS)} identical theorem signatures, comparator and axiom-audit driver.")
    print("Library and Solution source scan: no sorry, admit, custom axiom or unsafe declaration. Lean and comparator not run.")


if __name__ == "__main__":
    main()
