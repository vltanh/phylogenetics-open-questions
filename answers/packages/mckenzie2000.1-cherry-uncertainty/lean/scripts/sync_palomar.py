#!/usr/bin/env python3
"""Generate/check independent Challenge definitions and exact Solution signatures."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("Refinements", "refinement_iff", "s t a hsize"),
    ("Refinements", "expansion_cherries", "h"),
    ("Algorithm", "states_iff", "k t q"),
    ("Algorithm", "possible_iff", "k t c"),
    ("Algorithm", "state_bounds", "h"),
    ("Tests", "robust_event_bound", "w hw truth candidate reject"),
    ("Tests", "robust_level", "w hw truth candidate reject alpha delta base coverage"),
    ("Tests", "robust_level_reserved", "w hw truth candidate reject alpha delta base coverage"),
]


def artifacts():
    defs = (ROOT / "CherryUncertainty/Defs.lean").read_text()
    defs = defs[defs.index("namespace CherryUncertainty"):].rstrip()
    challenge = "module\npublic import Mathlib\n@[expose] public section\n\n"
    challenge += "-- BEGIN SHARED DEFINITIONS\n" + defs + "\n-- END SHARED DEFINITIONS\n\n"
    challenge += "namespace CherryUncertaintyChallenge\nopen CherryUncertainty\n\n"
    solution = "module\npublic import CherryUncertainty.Main\n@[expose] public section\n\n"
    solution += "namespace CherryUncertaintyChallenge\nopen CherryUncertainty\n\n"
    names = []
    for module, name, args in TARGETS:
        text = (ROOT / f"CherryUncertainty/{module}.lean").read_text()
        match = re.search(r"^theorem " + name + r"\b", text, re.M)
        assert match, name
        end = text.index(":=", match.start())
        signature = text[match.start():end].rstrip()
        challenge += signature + " := by\n  sorry\n\n"
        solution += signature + f" := by\n  exact CherryUncertainty.{name} {args}\n\n"
        names.append("CherryUncertaintyChallenge." + name)
    challenge += "end CherryUncertaintyChallenge\n"
    solution += "end CherryUncertaintyChallenge\n"
    config = {
        "challenge_module": "CherryUncertainty.Challenge",
        "solution_module": "CherryUncertainty.Solution",
        "theorem_names": names,
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "module\n" + "\n".join("import all CherryUncertainty." + name
        for name in ("Defs", "Refinements", "Algorithm", "Tests", "Main", "Solution")) + "\n\n"
    audit += "\n".join("#print axioms " + n for n in names) + "\n"
    return {
        "palomar/CherryUncertainty/Challenge.lean": challenge,
        "palomar/CherryUncertainty/Solution.lean": solution,
        "palomar/CherryUncertainty/comparator.json": json.dumps(config, indent=2) + "\n",
        "scripts/Audit.lean": audit,
    }


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    for path, expected in artifacts().items():
        target = ROOT / path
        if args.check:
            assert target.read_text() == expected, f"Drift in {path}"
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(expected)
    for path in (ROOT / "CherryUncertainty").glob("*.lean"):
        text = path.read_text()
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text), path
    print(f"Palomar definitions and {len(TARGETS)} signatures synchronized; no implementation holes.")


if __name__ == "__main__":
    main()
