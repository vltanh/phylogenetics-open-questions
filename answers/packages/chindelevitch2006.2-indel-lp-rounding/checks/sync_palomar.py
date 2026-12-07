"""Generate matched Palomar entry points from verified Lean declarations."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" if (ROOT / "lean/lakefile.toml").is_file() else ROOT
MODULE = "IndelRounding"
NAMESPACE = "IndelRoundingChallenge"
TARGETS = {
    "printed_infeasible": "P i hi a b ha hb hd",
    "anchor_bound": "P Q hQ e he a i hBefore hA hB",
    "mismatch_upper_cost": "P B",
    "shared_threshold_mismatch_mass": "x y",
    "asymmetric_affine_charge": "P hL Q hQ",
    "threshold_cost_expectation": "P Q hQ",
    "finite_threshold_bound": "P hL Q hQ",
    "symmetric_interval_prices": "a b m hm",
    "weighted_cover_step": "choices remaining hne covers price weight hp hw hcover",
    "star_opening_lower": "p q r I D₁ D₂ D₃ hI hD hpr hqr hp hr₂ hq hr₃",
}


def expected_files():
    lib = LEAN / MODULE
    source = "\n".join(path.read_text() for path in sorted(lib.glob("*.lean")))
    signatures = dict(re.findall(r"(?ms)^theorem (\w+)(.*?) := by\n", source))
    palomar = LEAN / "palomar" / MODULE
    config = {
        "challenge_module": f"{MODULE}.Challenge",
        "solution_module": f"{MODULE}.Solution",
        "theorem_names": [f"{NAMESPACE}.{name}" for name in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "external_kernels": {"nanoda": ["nanoda_bin"], "con-ron": ["con-ron", "--verified", "--jobs=1"]},
    }
    yield palomar / "comparator.json", json.dumps(config, indent=2) + "\n"
    for side, library_import in (("Challenge", "Defs"), ("Solution", "Cover")):
        out = [f"module\npublic import {MODULE}.{library_import}\n\npublic section\n",
               f"namespace {NAMESPACE}\nopen {MODULE} MeasureTheory\nopen scoped ENNReal\n"]
        for name, args in TARGETS.items():
            body = "sorry" if side == "Challenge" else f"exact {MODULE}.{name} {args}"
            out.append(f"theorem {name}{signatures[name]} := by\n  {body}\n")
        out.append(f"end {NAMESPACE}")
        yield palomar / f"{side}.lean", "\n".join(out) + "\n"
    out = [f"module\nimport {MODULE}.Solution", ""]
    out.extend(f"#print axioms {NAMESPACE}.{name}" for name in TARGETS)
    yield LEAN / "scripts/Audit.lean", "\n".join(out) + "\n"


def sync(check):
    for path, data in expected_files():
        if check:
            assert path.read_text() == data, f"generated source differs: {path}"
        else:
            path.write_text(data)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    sync(parser.parse_args().check)
