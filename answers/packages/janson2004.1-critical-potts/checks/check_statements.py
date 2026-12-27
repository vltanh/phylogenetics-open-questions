"""Synchronize draft target signatures and independent Challenge definitions."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "lean" / "CriticalPotts"
PALOMAR = ROOT / "lean" / "palomar" / "CriticalPotts"
NAMESPACE = "CriticalPottsTarget"


def expected_files():
    source = (LIBRARY / "Main.lean").read_text()
    declarations = re.findall(r"^theorem (.*?) := by\n  sorry$", source, re.M | re.S)
    assert len(declarations) == 5
    assert source.count("\n  sorry\n") == len(declarations)
    challenge = "import CriticalPotts.ChallengeDefs\n"
    solution = "import CriticalPotts.Main\n"
    common = (f"\nnoncomputable section\n\nopen CriticalPotts\n"
              f"\nnamespace {NAMESPACE}\n\n")
    challenge += common
    solution += common
    names = []
    for declaration in declarations:
        name = declaration.split(maxsplit=1)[0]
        names.append(f"{NAMESPACE}.{name}")
        challenge += f"theorem {declaration} := by\n  sorry\n\n"
        arguments = "h h₄ h₆ hₘ" if name == "four_state_cubic_drift" else "h"
        solution += (f"theorem {declaration} := by\n"
                     f"  exact CriticalPotts.{name} {arguments}\n\n")
    comparator = {
        "challenge_module": "CriticalPotts.Challenge",
        "solution_module": "CriticalPotts.Solution",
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
    print("Verified all five draft signatures and their independent definitions.")
