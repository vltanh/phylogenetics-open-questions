"""Synchronize draft target signatures and independent Challenge definitions."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "lean" / "AggregateSplits"
PALOMAR = ROOT / "lean" / "palomar" / "AggregateSplits"
NAMESPACE = "AggregateSplitsTarget"


def expected_files():
    source = (LIBRARY / "Main.lean").read_text()
    declarations = re.findall(r"^theorem (.*?) := by\n  sorry$", source, re.M | re.S)
    assert len(declarations) == 8
    assert source.count("\n  sorry\n") == len(declarations)
    challenge = "import AggregateSplits.ChallengeDefs\n"
    solution = "import AggregateSplits.Main\n"
    common = (f"\nnoncomputable section\n\nopen Filter MeasureTheory\nopen scoped BigOperators Classical ENNReal Topology\nopen AggregateSplits\n"
              f"\nnamespace {NAMESPACE}\n\n")
    challenge += common
    solution += common
    names = []
    for declaration in declarations:
        name = declaration.split(maxsplit=1)[0]
        names.append(f"{NAMESPACE}.{name}")
        challenge += f"theorem {declaration} := by\n  sorry\n\n"
        arguments = {
            "null_envelope": "family hne hc law t",
            "gaussian_mixture": "q A hA",
            "weighted_interval_dp": "weights table n i j hB hij hjn",
            "aggregate_power": "family hne n hn hd huniform hcount μ hμ α t hα ht calibrated slack",
            "common_shift_bound": "τ test hmeas hvalues",
            "pair_power_upper": "crosses τ u α hα hτ small calibrated",
            "confidence_coverage": "family s hu S hS μ ho hi t c γ η ht hc cut interval",
            "confidence_nonempty": "family hne y t c hc",
        }[name]
        solution += (f"theorem {declaration} := by\n"
                     f"  exact AggregateSplits.{name}" + (f" {arguments}" if arguments else "") + "\n\n")
    comparator = {
        "challenge_module": "AggregateSplits.Challenge",
        "solution_module": "AggregateSplits.Solution",
        "theorem_names": names,
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        "ChallengeDefs.lean": (LIBRARY / "Core.lean").read_text(),
        "Challenge.lean": challenge + f"end {NAMESPACE}\n",
        "Solution.lean": solution + f"end {NAMESPACE}\n",
        "comparator.json": json.dumps(comparator, indent=2) + "\n",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for name, text in expected_files().items():
        path = PALOMAR / name
        if args.write:
            path.write_text(text)
        else:
            assert path.read_text() == text, f"{name} differs from the library draft"
    print("Verified all eight draft signatures and their independent definitions.")
