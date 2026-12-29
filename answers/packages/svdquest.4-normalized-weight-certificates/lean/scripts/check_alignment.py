#!/usr/bin/env python3
"""Check copied definitions, exact statement alignment, and proof placeholder policy.

This is a source-level audit. It does not invoke Lean or establish kernel acceptance.
"""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "palomar" / "WeightCertificates"
NAMES = ["rowBound_formula", "normalized_row_sharp", "advantage_le", "advantage_attained",
         "robust_unique_iff", "robust_optimal_iff", "row_shift", "pointwise_certificate", "transformed_scores_prefer"]


def definitions(text):
    return text.split("-- BEGIN SHARED DEFINITIONS", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]


def statement(text, name):
    start = text.index("theorem " + name + " ")
    end = text.index(":= by", start)
    return " ".join(text[start:end].split())


def main():
    source = (ROOT / "WeightCertificates" / "Main.lean").read_text()
    defs = (ROOT / "WeightCertificates" / "Defs.lean").read_text()
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    assert definitions(defs) == definitions(challenge)
    for name in NAMES:
        assert statement(source, name) == statement(challenge, name) == statement(solution, name), name
    for path in [ROOT / "WeightCertificates" / "Defs.lean",
                 ROOT / "WeightCertificates" / "Main.lean", PALOMAR / "Solution.lean"]:
        code = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", code), path
    assert len(re.findall(r"(?m)^  sorry$", challenge)) == len(NAMES)
    print("PASS: identical definitions; nine exact Challenge/Solution/library statements; "
          "no proof placeholders or extra axiom declarations outside Challenge. Lean not run.")


if __name__ == "__main__":
    main()
