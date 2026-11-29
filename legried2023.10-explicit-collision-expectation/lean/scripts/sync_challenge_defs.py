#!/usr/bin/env python3
"""Keep independent Challenge definitions and theorem statements synchronized.

This script never reads proof terms. It copies only definition blocks and checks
the selected theorem declarations against the library and Solution.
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
    blocks = []
    for module in MODULES:
        lines = (ROOT / "GDLCollision" / (module + ".lean")).read_text().splitlines(keepends=True)
        for i, line in enumerate(lines):
            if re.match(r"^(noncomputable )?def ", line):
                j = i + 1
                while j < len(lines) and (lines[j].isspace() or
                                         (lines[j] and lines[j][0].isspace())):
                    j += 1
                blocks.append("".join(lines[i:j]).rstrip())
    return ("namespace GDLCollision\n\nnoncomputable section\n\n" +
            "\n\n".join(blocks) + "\n\nend\nend GDLCollision\n")


def statement(text, name):
    match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by", text, re.M)
    if not match:
        raise ValueError(f"Missing theorem {name}")
    return match.group(0)[:-len(" := by")]


def main():
    challenge = ROOT / "palomar/GDLCollision/Challenge.lean"
    text = challenge.read_text()
    left = text.index(BEGIN) + len(BEGIN)
    right = text.index(END)
    expected = model_definitions()
    if "--check" in sys.argv:
        assert text[left:right] == expected, "Challenge definitions differ from library"
    else:
        text = text[:left] + expected + text[right:]
        challenge.write_text(text)
    solution = (ROOT / "palomar/GDLCollision/Solution.lean").read_text()
    for module, name in TARGETS:
        source = (ROOT / "GDLCollision" / (module + ".lean")).read_text()
        expected_statement = statement(source, name)
        assert statement(text, name) == expected_statement, f"Challenge statement differs: {name}"
        assert statement(solution, name) == expected_statement, f"Solution statement differs: {name}"
    print("Challenge definitions and all ten theorem statements match the library exactly.")


if __name__ == "__main__":
    main()
