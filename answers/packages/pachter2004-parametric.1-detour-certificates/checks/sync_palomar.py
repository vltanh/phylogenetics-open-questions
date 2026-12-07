"""Generate matched Palomar entry points from verified Lean declarations."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" if (ROOT / "lean/lakefile.toml").is_file() else ROOT
MODULE = "AlignmentDetours"
NAMESPACE = "AlignmentDetoursChallenge"
TARGETS = {
    "alignment_arc_increases_rank": "n m u v h",
    "retained_path_count": "x y p",
    "projection_preserves_conserved_summary": "a b hD hI hT",
    "strict_cost_iff_hull_omits_zero": "rows finite",
    "splice_difference": "edge label s t a b before p q after hp hq h",
    "realizable_excludes_balanced_detours": "edge label s t chosen hc L hr",
    "realizable_iff_detour_hull": "edge label s t chosen hc hf decompose",
    "marked_balance_obstructs_cost": "D L h w",
    "two_best_survive_translation": "w A delta hfinite v",
    "coordinate_potentials_imply_margin": "edge label w s t chosen L hnonneg hbounded hpot"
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
    for side, library_import in (("Challenge", "Defs"), ("Solution", "Results")):
        out = [f"module\npublic import {MODULE}.{library_import}\n\npublic section\n",
               f"namespace {NAMESPACE}\nopen {MODULE}\n"]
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
