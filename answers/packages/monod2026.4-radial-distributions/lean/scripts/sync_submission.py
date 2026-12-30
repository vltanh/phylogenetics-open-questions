#!/usr/bin/env python3
"""Copy independent definitions and literal target signatures; never execute Lean."""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Geometry", "within_cone_distance", "r hr h g"),
    ("Geometry", "star_radius", "r hr h hmono hzero"),
    ("Geometry", "nearby_rank_rigidity", "r s hr h g hg δ hsep hnear"),
    ("Cubes", "rebase_involutive", "a"),
    ("Cubes", "volume_rebase", "a s"),
    ("Cubes", "variation_ball_covered", "r hr x hx"),
    ("Cubes", "variation_ball_volume", "r hr"),
    ("Chambers", "chamber_volume", "d r"),
    ("Atlas", "cone_distance", "rank hr x y"),
    ("Atlas", "fan_star_ball_volume", "rank hsurj r hr"),
    ("Atlas", "variation_ball_stays_ordered", "x y δ r hsep hrδ hd"),
    ("Atlas", "fan_deep_ball_volume", "rank hinj hsurj j x δ r hsep hr hrδ"),
    ("Atlas", "fan_ball_volume_bound", "rank hsurj a r hr"),
    ("Radial", "radial_moment", "d hd p b hp hb"),
    ("Radial", "dimension_radial_moment", "d hd p b hp hb"),
    ("Radial", "shell_power_integral", "d p b hp hb"),
    ("Radial", "fan_star_normalizer", "rank hsurj p b hp hb"),
    ("Radial", "gamma_coordinate_density", "d p q hq"),
    ("Radial", "gamma_sampler_probability", "d hd p hp"),
    ("Radial", "gammaScale_sigma", "d p σ hp hσ"),
    ("Histories", "history_factorial_identity", "d"),
    ("Histories", "center_normalizer_ratio", "d hd p b hp hb"),
    ("Histories", "center_normalizer_ratio_gt_one", "d hd p b hp hb"),
    ("Center", "ballIntegral_deep_limit", "d p b δ C c hp hb hδ V hmeas hbound hlocal"),
    ("Center", "fan_ball_finite", "rank hsurj a r"),
    ("Center", "fan_center_limit", "rank hinj hsurj j x δ hδ hsep p b hp hb"),
]
VARIABLES = {
    "Geometry": "variable {E : Type*} [Fintype E] [Nonempty E]\n",
    "Cubes": "variable {E : Type*} [Fintype E] [DecidableEq E]\n",
}


def signature(module, name):
    source = (ROOT / "RadialDistributions" / f"{module}.lean").read_text()
    start = source.index("theorem " + name + " ")
    end = source.index(" := by", start)
    return source[start:end]


definitions = (ROOT / "RadialDistributions/Defs.lean").read_text()
definitions = definitions.replace("namespace RadialDistributions", "namespace RadialDistributionsChallenge")
definitions = definitions.rsplit("end RadialDistributions", 1)[0]
challenge = definitions + "\n"
solution = definitions.replace("import Mathlib", "import RadialDistributions.Center") + "\n"
solution += """
private theorem historyCount_eq (d : ℕ) :
    historyCount d = RadialDistributions.historyCount d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [historyCount, RadialDistributions.historyCount, ih]

"""
current = None
for module, name, args in TARGETS:
    if module != current:
        if current is not None:
            challenge += f"end {current}Targets\n\n"
            solution += f"end {current}Targets\n\n"
        current = module
        header = f"section {module}Targets\n" + VARIABLES.get(module, "") + "\n"
        challenge += header
        solution += header
    sig = signature(module, name)
    challenge += sig + " := by\n  sorry\n\n"
    solution += sig + " := by\n"
    if module == "Histories":
        if name != "history_factorial_identity":
            solution += "  unfold starNormalizer\n"
        solution += "  rw [historyCount_eq]\n"
    solution += "  exact RadialDistributions." + name + " " + args + "\n\n"
footer = f"end {current}Targets\n\nend RadialDistributionsChallenge\n"
challenge += footer
solution += footer
folder = ROOT / "palomar/RadialDistributions"
(folder / "Challenge.lean").write_text(challenge)
(folder / "Solution.lean").write_text(solution)
config = {
    "challenge_module": "RadialDistributions.Challenge",
    "solution_module": "RadialDistributions.Solution",
    "theorem_names": ["RadialDistributionsChallenge." + name for _, name, _ in TARGETS],
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}
(folder / "comparator.json").write_text(json.dumps(config, indent=2) + "\n")
audit = "import RadialDistributions.Center\n\n"
audit += "".join("#print axioms RadialDistributions." + name + "\n" for _, name, _ in TARGETS)
(ROOT / "scripts/Audit.lean").write_text(audit)
print(f"Synchronized {len(TARGETS)} independent Challenge/Solution targets.")
