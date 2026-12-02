"""Synchronize draft target signatures and independent Challenge definitions."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "lean" / "PooledQuartets"
PALOMAR = ROOT / "lean" / "palomar" / "PooledQuartets"
NAMESPACE = "PooledQuartetsTarget"


def expected_files():
    source = (LIBRARY / "Main.lean").read_text()
    declarations = re.findall(r"^theorem (.*?) := by\n  sorry$", source, re.M | re.S)
    assert len(declarations) == 4
    assert source.count("\n  sorry\n") == len(declarations)
    challenge = "import PooledQuartets.ChallengeDefs\n"
    solution = "import PooledQuartets.Main\n"
    common = (f"\nnoncomputable section\n\nopen PooledQuartets\n"
              f"\nnamespace {NAMESPACE}\n\n")
    challenge += common
    solution += common
    names = []
    for declaration in declarations:
        name = declaration.split(maxsplit=1)[0]
        names.append(f"{NAMESPACE}.{name}")
        challenge += f"theorem {declaration} := by\n  sorry\n\n"
        arguments = {
            "pooled_rank": "hr hj M truth pool proposal",
            "decode_exact": "hg hr truth pilot",
            "split_bit_lower_bound": "S hg pilot strategy hExact",
            "gapped_rank": "σ empirical τ γ ε hτ hε hgap nonneg positive_gap error",
        }[name]
        solution += (f"theorem {declaration} := by\n"
                     f"  exact PooledQuartets.{name} {arguments}\n\n")
    comparator = {
        "challenge_module": "PooledQuartets.Challenge",
        "solution_module": "PooledQuartets.Solution",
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
    print("Verified all four draft signatures and their independent definitions.")
