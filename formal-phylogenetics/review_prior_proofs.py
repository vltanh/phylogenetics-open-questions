"""Check the named proof dependencies of catalogue or pre-catalogue projects."""
import argparse
import csv
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
PROJECTS = {
    "ng2000.1-birooted-quartets": (
        ('Birooted',),
        (
            "Birooted.fixed_distance_iff",
            "Birooted.amplified_size_gap",
        ),
    ),
    "allman2006.1-covarion-identifiability": (
        ('Covarion',),
        (
            "Covarion.recover_hidden_joint",
            "Covarion.binary_jets",
        ),
    ),
    "discordance-and-collapse/independent-coverage": (
        ('Decisiveness.Sampling',),
        (
            "Decisiveness.failure_probability_le",
        ),
    ),
    "than2013.1-deep-coalescence": (
        ('Spectrum', 'Counterexample'),
        (
            "HeightProfile.BranchTree.spectrum",
            "DeepCoalescence.cherry_counterexample",
        ),
    ),
    "allman2008-gamma.1-f81-gamma-invariant": (
        ('Reversible', 'Invariant'),
        (
            "GTR.repeated_readings_injective",
            "F81.separateLaw_injective",
        ),
    ),
    "finite-rate-pairwise": (
        ('Incidence', 'Rigidity'),
        (
            "PairwiseRates.regular_incidence_null",
            "PairwiseRates.normalized_dilation",
        ),
    ),
    "herbst2019.2-fitch-ancestral-reconstruction": (
        ('Literal', 'Positive', 'Safety'),
        (
            "Fitch.Literal.literal_all_trees",
            "Fitch.Literal.six_state_direct",
            "Fitch.Safety.sharp_threshold",
            "Fitch.Positive.two_candidate_all_alphabets",
        ),
    ),
    "herbst2017.2-fitch-extremal": (
        ('Fitch.OutputSet',),
        (
            "Fitch.odd_exact_set",
        ),
    ),
    "steel1995.1-fitch-minimum-support": (
        ('FitchSupport',),
        (
            "FitchSupport.even_tree_result",
            "FitchSupport.odd_tree_result",
            "FitchSupport.le_three_iff",
        ),
    ),
    "hendriksen2019.1-hgt-distance-realization": (
        ('Quartet',),
        (
            "HGT.Quartet.quartet_realization",
        ),
    ),
    "clifton2025.3-leaf-induced-growth": (
        ('Solution',),
        (
            "LeafGrowth.exact_growth",
            "LeafGrowth.growth_order",
            "LeafGrowth.sparse_deletion_bounds",
        ),
    ),
    "minimum-flips": (
        ('MinimumFlips',),
        (
            "MinimumFlips.reduction",
        ),
    ),
    "pairwise-rate-calibration": (
        ('Calibration.GammaTripod',),
        (
            "RateCalibration.GammaTripod.five_readings_identify",
        ),
    ),
    "vinzant2009.1-parametric-alignment": (
        ('Matrix', 'Reversible'),
        (
            "ParametricAlignment.Matrix.marker_charge_both",
            "ParametricAlignment.Reversible.four_terms",
        ),
    ),
    "fischer2023-balance.22-pda-colless": (
        ('Colless',),
        (
            "Colless.pda_mean",
            "Colless.pda_variance",
        ),
    ),
    "chor2001.3-quartet-above-average": (
        ('Quartet',),
        (
            "Quartet.exists_above_of_energy",
        ),
    ),
    "degnan2015.1-wicked-forests": (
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


def catalogue_projects():
    tracker = ROOT / "formal-phylogenetics" / "drafts.tsv"
    with tracker.open(newline="") as handle:
        rows = csv.DictReader(handle, delimiter="\t")
        result = {}
        for row in rows:
            if row["Review"] == "Pending":
                continue
            name = row["Directory"]
            modules = row["Lean imports"].split()
            theorems = row["Representative Lean declarations"].split()
            if not modules or not theorems:
                raise ValueError(f"{name} has no recorded proof declarations")
            if not (ROOT / name).is_dir() or (ROOT / name).is_symlink():
                raise ValueError(f"{name} lacks a physical project directory")
            result[name] = (modules, theorems)
    return result


def check_project(name, modules, theorems):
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
    parser.add_argument("--catalogue", action="store_true",
                        help="check the proof declarations of every reviewed draft in drafts.tsv")
    parser.add_argument("project", nargs="?", help="restrict the check to a project directory")
    args = parser.parse_args()
    projects = catalogue_projects() if args.catalogue else PROJECTS
    if args.project and args.project not in projects:
        parser.error(f"unknown project {args.project!r} in the selected index")
    for name in ([args.project] if args.project else projects):
        check_project(name, *projects[name])
