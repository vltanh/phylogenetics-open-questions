"""Synchronize Palomar declarations with the verified library."""

import json
from pathlib import Path
import re


THEOREMS = {
    "tilted_second_moment": "",
    "tilted_positive_drift": "",
    "square_tilt_is_probability": "",
    "square_tilt_product": "f",
    "likelihood_ratio_tail_upper": "r D hr hD s",
    "length_conditioned_tail_upper": "r D hr hD hb s",
    "square_tilt_event_lower": "event s hevent hband",
    "padded_two_specialization": "x I hI",
    "rawOdds_contains_domain": "hL q hq D x hD I hI",
    "two_length_mass_normalized": "",
    "tilted_subcritical_moment": "β hβ hβ2",
    "power_likelihood_ratio_tail_upper": "r D hr hD s β hβ",
}

LEAN = Path(__file__).resolve().parents[1] / "lean"
NAMESPACE = "ForwardExponentChallenge"


def synchronize():
    library = (LEAN / "ForwardExponent/Main.lean").read_text()
    targets = LEAN / "palomar/ForwardExponent"
    for module in ("Challenge", "Solution"):
        dependency = "Defs" if module == "Challenge" else "Main"
        sections = [
            f"import ForwardExponent.{dependency}",
            "set_option autoImplicit false",
            "open ForwardExponent\nopen scoped BigOperators",
            f"namespace {NAMESPACE}",
        ]
        for name, arguments in THEOREMS.items():
            declaration = re.search(rf"^theorem {name}\b.*? := by", library, re.MULTILINE | re.DOTALL)
            if declaration is None:
                raise ValueError(f"No library declaration for {name}")
            proof = ("sorry" if module == "Challenge" else
                     f"exact ForwardExponent.{name}{' ' + arguments if arguments else ''}")
            sections.append(f"{declaration.group()}\n  {proof}")
        sections.append(f"end {NAMESPACE}")
        (targets / f"{module}.lean").write_text("\n\n".join(sections) + "\n")
    config = json.loads((targets / "comparator.json").read_text())
    alignment = json.loads((targets / "formalization.yaml").read_text())["alignment"]["statements"]
    names = [f"{NAMESPACE}.{name}" for name in THEOREMS]
    if names != config["theorem_names"] or names != [entry["lean"] for entry in alignment]:
        raise ValueError("The Palomar manifests must list the verified declarations in source order")


if __name__ == "__main__":
    synchronize()
