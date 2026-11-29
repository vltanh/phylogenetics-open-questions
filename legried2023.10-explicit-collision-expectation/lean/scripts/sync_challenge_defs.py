#!/usr/bin/env python3
"""Audit shared proof-free model definitions and independent Challenge statements.

The Challenge imports canonical model definitions and no result module.
The selected theorem declarations are checked against the library and Solution.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
MODULES = [
    "Counts", "Mixture", "Coefficients", "Analytic", "CountCoefficients",
    "Survival", "Denominator", "Tail", "ClosedKernel", "Numerator",
]
TARGETS = [
    ("CountCoefficients", "positiveMass_closed"),
    ("CountCoefficients", "positiveMoment_closed"),
    ("Survival", "survivalDenominator_lower"),
    ("Survival", "survivalDenominator_pos"),
    ("Survival", "conditionalCollision_bounds"),
    ("Denominator", "survivalDenominator_closed"),
    ("Numerator", "survivalNumerator_closed"),
    ("Numerator", "conditionalCollision_closed"),
    ("Numerator", "conditionalCollision_zero_stem"),
    ("Tail", "conditionalCollision_tail"),
]
BEGIN = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"


def model_definitions():
    source = (ROOT / "GDLCollision/Defs.lean").read_text()
    assert not re.search(r"^\s*(theorem|lemma|axiom)\b", source, re.M)
    assert not re.search(r"\bsorry\b", source)
    assert not re.search(r"^public import GDLCollision\.", source, re.M)
    assert len(re.findall(r"^(?:noncomputable )?def ", source, re.M)) == 26
    return source


def statement(text, name):
    match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by", text, re.M)
    if not match:
        raise ValueError(f"Missing theorem {name}")
    return match.group(0)[:-len(" := by")]


def main():
    challenge = ROOT / "palomar/GDLCollision/Challenge.lean"
    text = challenge.read_text()
    model_definitions()
    imports = re.findall(r"^public import (.*)$", text, re.M)
    assert imports == ["GDLCollision.Defs"], imports
    solution = (ROOT / "palomar/GDLCollision/Solution.lean").read_text()
    for module, name in TARGETS:
        source = (ROOT / "GDLCollision" / (module + ".lean")).read_text()
        expected_statement = statement(source, name)
        assert statement(text, name) == expected_statement, f"Challenge statement differs: {name}"
        assert statement(solution, name) == expected_statement, f"Solution statement differs: {name}"
    print("Challenge imports 26 canonical pure definitions; all ten statements match library and Solution.")


if __name__ == "__main__":
    main()
