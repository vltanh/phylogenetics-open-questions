#!/usr/bin/env python3
"""Reproduce the independent Palomar statements and proof replay; never invokes Lean."""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["Defs", "Core", "Radius", "Sequential", "Sharp", "Limits"]
TARGETS = [
    "blend_minorant", "gap_nonneg", "risk_convex_sq", "mean_variance",
    "coupled_contrast", "coupling_potential_lower", "certificate_quadratic",
    "quadratic_implies_radius", "radius_quadratic", "radius_ge_transport",
    "radius_le_iff", "radius_better_than_triangle", "certified_distance",
    "certified_tolerance", "certified_enclosure", "sturm_weights", "sturm_credit",
    "sturm_certified_distance", "star_path_center", "star_path_credit",
    "star_risk_increment", "star_population_minimum", "star_law",
    "star_plan_coupling", "star_transport_cost", "star_radial_lipschitz",
    "star_transport_optimal", "star_gap_value", "star_sharp_radius",
    "star_positive_path_mass", "all_pairs_attained", "line_risk_identity",
    "line_mean", "line_plan", "line_cost", "radius_zero_gap",
    "positive_gap_sharp_example", "line_law", "line_all_coupling_cost",
    "zero_gap_sharp_example", "radius_tendsto_zero",
    "risk_credit_radius_tendsto_zero", "eventual_tolerance",
]


def body(text: str) -> str:
    return text.split("namespace CertifiedStopping\n", 1)[1].rsplit(
        "\nend CertifiedStopping", 1
    )[0].strip()


def expected_files() -> dict[Path, str]:
    texts = {name: (ROOT / "CertifiedStopping" / f"{name}.lean").read_text()
             for name in MODULES}
    defs = texts["Defs"].split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
        "-- END SHARED DEFINITIONS", 1
    )[0].rstrip()
    signatures = {}
    for name, source in texts.items():
        for match in re.finditer(r"(?ms)^theorem (\w+)\b.*?(?=^theorem |\Z)", source):
            theorem = match.group(1)
            if theorem in TARGETS:
                declaration = match.group(0).split(":= by", 1)[0].rstrip()
                if ":=" in declaration:
                    raise ValueError(f"Unexpected declaration delimiter in {theorem}")
                signatures[theorem] = declaration
    assert set(signatures) == set(TARGETS), set(TARGETS) - set(signatures)
    header = "import Mathlib\n\nnoncomputable section\n\nnamespace CertifiedStopping\n"
    challenge = header + "open scoped BigOperators\nopen Filter Topology\n\n"
    challenge += "/-! Independent statement file. The only intentional holes in this package. -/\n\n"
    challenge += "-- BEGIN SHARED DEFINITIONS\n" + defs + "\n-- END SHARED DEFINITIONS\n\n"
    challenge += "\n\n".join(signatures[name] + " := by\n  sorry" for name in TARGETS)
    challenge += "\n\nend CertifiedStopping\n"
    solution = header + "\n/-! Standalone proof replay; imports no Challenge or canonical project module. -/\n"
    for name in MODULES:
        solution += f"\n-- Canonical replay: {name}.lean\n" + body(texts[name]) + "\n"
    solution += "\nend CertifiedStopping\n"
    config = {
        "challenge_module": "CertifiedStopping.Challenge",
        "solution_module": "CertifiedStopping.Solution",
        "theorem_names": [f"CertifiedStopping.{name}" for name in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import CertifiedStopping.Main\n\n-- Prepared for later elaboration; not executed.\n"
    audit += "\n".join(f"#print axioms CertifiedStopping.{name}" for name in TARGETS) + "\n"
    palomar = ROOT / "palomar" / "CertifiedStopping"
    return {
        palomar / "Challenge.lean": challenge,
        palomar / "Solution.lean": solution,
        palomar / "comparator.json": json.dumps(config, indent=2) + "\n",
        ROOT / "scripts" / "Audit.lean": audit,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    expected = expected_files()
    for path, content in expected.items():
        if args.check:
            if not path.exists() or path.read_text() != content:
                raise SystemExit(f"Stale generated file: {path.relative_to(ROOT)}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    canonical = "\n".join((ROOT / "CertifiedStopping" / f"{m}.lean").read_text()
                          for m in MODULES)
    # Strip comments before searching executable declaration text.
    stripped = re.sub(r"/\-.*?\-/|--[^\n]*", "", canonical, flags=re.S)
    assert not re.search(r"\b(sorry|admit|axiom)\b", stripped)
    solution = expected[ROOT / "palomar" / "CertifiedStopping" / "Solution.lean"]
    assert solution.count("import ") == 1 and solution.startswith("import Mathlib\n")
    print(json.dumps({"source_sync": "passed", "targets": len(TARGETS),
                      "proof_holes": 0, "lean_elaboration": "not run"}, indent=2))


if __name__ == "__main__":
    main()
