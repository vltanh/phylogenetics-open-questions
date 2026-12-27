"""Synchronize draft target signatures and independent Challenge definitions."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "lean" / "GroupComplexity"
PALOMAR = ROOT / "lean" / "palomar" / "GroupComplexity"
NAMESPACE = "GroupComplexityTarget"


def expected_files():
    source = (LIBRARY / "Main.lean").read_text()
    declarations = re.findall(r"^theorem (.*?) := by\n  sorry$", source, re.M | re.S)
    assert len(declarations) == 9
    assert source.count("\n  sorry\n") == len(declarations)
    challenge = "import GroupComplexity.ChallengeDefs\n"
    solution = "import GroupComplexity.Main\n"
    common = (f"\nnoncomputable section\n\nopen scoped NNReal\nopen GroupComplexity\n"
              f"\nnamespace {NAMESPACE}\n\n")
    challenge += common
    solution += common
    names = []
    for declaration in declarations:
        name = declaration.split(maxsplit=1)[0]
        names.append(f"{NAMESPACE}.{name}")
        challenge += f"theorem {declaration} := by\n  sorry\n\n"
        arguments = {
            "subgroup_bound": "H n d",
            "arity_bound": "n d",
            "two_output_degree": "hab d",
            "matched_lift": "f hc a b ha hb m w hwa hm",
            "central_criterion": "f hs hc",
            "central_degree": "f hs hc hk hn",
            "power_lift": "f hs hn A B ha hb hm",
            "nonnegative_locus": "f hs hn hd x",
            "degree_eight_fiber": "",
        }[name]
        solution += (f"theorem {declaration} := by\n"
                     f"  exact GroupComplexity.{name}" + (f" {arguments}" if arguments else "") + "\n\n")
    comparator = {
        "challenge_module": "GroupComplexity.Challenge",
        "solution_module": "GroupComplexity.Solution",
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
    print("Verified all nine draft signatures and their independent definitions.")
