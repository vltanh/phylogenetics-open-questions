"""Print and check representative Lean proof dependencies for the pre-catalogue projects."""
import argparse
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
PROJECTS = {
    "q190-birooted-quartets": (
        ('Birooted',),
        (
            "Birooted.fixed_distance_iff",
            "Birooted.amplified_size_gap",
        ),
    ),
    "q048-covarion-identifiability": (
        ('Covarion',),
        (
            "Covarion.recover_hidden_joint",
            "Covarion.binary_jets",
        ),
    ),
    "q175-discordance-and-collapse/independent-coverage": (
        ('Decisiveness.Sampling',),
        (
            "Decisiveness.failure_probability_le",
        ),
    ),
    "q163-deep-coalescence": (
        ('Spectrum', 'Counterexample'),
        (
            "HeightProfile.BranchTree.spectrum",
            "DeepCoalescence.cherry_counterexample",
        ),
    ),
    "q072-f81-gamma-invariant": (
        ('Reversible', 'Invariant'),
        (
            "GTR.repeated_readings_injective",
            "F81.separateLaw_injective",
        ),
    ),
    "q180-finite-rate-pairwise": (
        ('Incidence', 'Rigidity'),
        (
            "PairwiseRates.regular_incidence_null",
            "PairwiseRates.normalized_dilation",
        ),
    ),
    "q166-fitch-ancestral-reconstruction": (
        ('Literal', 'Positive', 'Safety'),
        (
            "Fitch.Literal.literal_all_trees",
            "Fitch.Literal.six_state_direct",
            "Fitch.Safety.sharp_threshold",
            "Fitch.Positive.two_candidate_all_alphabets",
        ),
    ),
    "q181-fitch-extremal": (
        ('Fitch.OutputSet',),
        (
            "Fitch.odd_exact_set",
        ),
    ),
    "q182-fitch-minimum-support": (
        ('FitchSupport',),
        (
            "FitchSupport.even_tree_result",
            "FitchSupport.odd_tree_result",
            "FitchSupport.le_three_iff",
        ),
    ),
    "q165-hgt-distance-realization": (
        ('Quartet',),
        (
            "HGT.Quartet.quartet_realization",
        ),
    ),
    "q185-leaf-induced-growth": (
        ('Solution',),
        (
            "LeafGrowth.exact_growth",
            "LeafGrowth.growth_order",
            "LeafGrowth.sparse_deletion_bounds",
        ),
    ),
    "q164-minimum-flips": (
        ('MinimumFlips',),
        (
            "MinimumFlips.reduction",
        ),
    ),
    "q179-pairwise-rate-calibration": (
        ('Calibration.GammaTripod',),
        (
            "RateCalibration.GammaTripod.five_readings_identify",
        ),
    ),
    "q169-parametric-alignment": (
        ('Matrix', 'Reversible'),
        (
            "ParametricAlignment.Matrix.marker_charge_both",
            "ParametricAlignment.Reversible.four_terms",
        ),
    ),
    "q287-pda-colless": (
        ('Colless',),
        (
            "Colless.pda_mean",
            "Colless.pda_variance",
        ),
    ),
    "q195-quartet-above-average": (
        ('Quartet',),
        (
            "Quartet.exists_above_of_energy",
        ),
    ),
    "q191-wicked-forests": (
        ('WickedForests.Finite', 'WickedForests.Construction'),
        (
            "WickedForests.six_upper_check",
            "WickedForests.seven_upper_check",
            "WickedForests.eight_four_cherry_upper_check",
            "WickedForests.Comb.sorted_unique_min",
        ),
    ),
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
COMPILED = {
    "Fitch.Literal.literal_all_trees",
    "Fitch.Literal.six_state_direct",
    "WickedForests.six_upper_check",
    "WickedForests.seven_upper_check",
    "WickedForests.eight_four_cherry_upper_check",
}


def check_project(name):
    modules, theorems = PROJECTS[name]
    commands = [f"import {module}" for module in modules]
    commands.extend(f"#print axioms {theorem}" for theorem in theorems)
    with TemporaryDirectory() as temp:
        probe = Path(temp, "Review.lean")
        probe.write_text("\n".join(commands) + "\n")
        run = subprocess.run(
            ["lake", "env", "lean", str(probe)], cwd=ROOT / name,
            capture_output=True, text=True,
        )
    print(run.stdout, end="", flush=True)
    if run.returncode:
        raise RuntimeError(f"{name} failed to load: {run.stderr}")
    for theorem in theorems:
        pattern = rf"'{re.escape(theorem)}' depends on axioms:\s*\[([^\]]*)\]"
        match = re.search(pattern, run.stdout)
        if not match:
            if f"'{theorem}' does not depend on any axioms" in run.stdout:
                continue
            raise ValueError(f"Missing dependency report for {theorem}")
        actual = {axiom.strip() for axiom in match[1].split(",") if axiom.strip()}
        allowed = STANDARD | ({"Lean.ofReduceBool"} if theorem in COMPILED else set())
        if extra := actual - allowed:
            raise ValueError(f"{theorem} uses unexpected axioms: {sorted(extra)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", choices=sorted(PROJECTS), nargs="?")
    args = parser.parse_args()
    for project in ([args.project] if args.project else PROJECTS):
        check_project(project)
