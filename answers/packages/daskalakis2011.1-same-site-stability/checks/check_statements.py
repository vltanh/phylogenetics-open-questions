"""Synchronize draft target signatures and independent Challenge definitions."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "lean" / "SameSite"
PALOMAR = ROOT / "lean" / "palomar" / "SameSite"
NAMESPACE = "SameSiteTarget"


def expected_files():
    source = (LIBRARY / "Main.lean").read_text()
    declarations = re.findall(r"^theorem (.*?) := by\n  sorry$", source, re.M | re.S)
    assert len(declarations) == 6
    assert source.count("\n  sorry\n") == len(declarations)
    challenge = "import SameSite.ChallengeDefs\n"
    solution = "import SameSite.Main\n"
    common = (f"\nnoncomputable section\n\nopen scoped BigOperators\nopen SameSite\n"
              f"\nnamespace {NAMESPACE}\n\n")
    challenge += common
    solution += common
    names = []
    for declaration in declarations:
        name = declaration.split(maxsplit=1)[0]
        names.append(f"{NAMESPACE}.{name}")
        challenge += f"theorem {declaration} := by\n  sorry\n\n"
        arguments = {
            "second_moment": "k p q hp hq",
            "same_site_transfer": "p q hp hq a ha",
            "grid_error": "hn C hC p q hp hq a ha baseline",
            "logarithmic_sites": "hn C δ hC hδ hδone p q hp hq a ha baseline moment sites",
            "radius_controls_moment": "r hr C f g hC hf hfg d h hd hh near",
            "selected_cherry": "θ hθ hθone",
        }[name]
        solution += (f"theorem {declaration} := by\n"
                     f"  exact SameSite.{name}" + (f" {arguments}" if arguments else "") + "\n\n")
    comparator = {
        "challenge_module": "SameSite.Challenge",
        "solution_module": "SameSite.Solution",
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
    print("Verified all six draft signatures and their independent definitions.")
