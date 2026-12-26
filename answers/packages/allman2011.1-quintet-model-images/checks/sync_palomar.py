#!/usr/bin/env python3
"""Synchronize independent Challenge/Solution statements and the target list."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "lean/QuintetImages"
PAL = ROOT / "lean/palomar/QuintetImages"
MODULES = ("Codec", "Balanced", "OtherShapes", "Fibres", "Witnesses")


def main():
    PAL.mkdir(parents=True, exist_ok=True)
    headers = []
    for module in MODULES:
        headers.extend(re.finditer(
            r"^theorem\s+(\w+)\b.*?(?= := by)",
            (LIB / (module + ".lean")).read_text(), re.M | re.S))
    names = [m.group(1) for m in headers]
    assert names and len(set(names)) == len(names)
    challenge = ["import QuintetImages.Defs\n\nnoncomputable section\n"
                 "open QuintetImages\nnamespace QuintetImagesChallenge\n"]
    solution = ["import QuintetImages.Witnesses\n\nnoncomputable section\n"
                "open QuintetImages\nnamespace QuintetImagesChallenge\n"]
    for m in headers:
        name, header = m.group(1), m.group(0)
        bindings = {'prime_nodes': 'p hp hinj', 'sample_open': 'p hp i e', 'sparse_zero': 'p hp hinj s b', 'group_powers': 'a b c', 'invariant_test': 'a b c p hp hinj D hD', 'sample_lower_bound': 's hr x', 'six_contrast': 'x y z t', 'six_average': 'x y z t a b c d', 'balanced_nontrivial': 'x y z hy hz'}
        if name in bindings:
            arguments = bindings[name]
        elif name == "balanced_reconstruction":
            arguments = "d h hx hr"
        elif name in ("caterpillar_reconstruction", "pseudo_reconstruction"):
            arguments = "d h hx hy"
        elif name == "balanced_fibre":
            arguments = "x y z x' y' z' hy hy'"
        elif name in ("caterpillar_fibre", "pseudo_fibre"):
            arguments = "x y w x' y' w'"
        elif "coordinate_image" in name or "decode_encode" in name or "encode_mass" in name:
            arguments = "d"
        elif "image" in name:
            arguments = "u"
        else:
            arguments = ""
        challenge.append(header + " := by\n  sorry\n")
        solution.append(header + " := by\n  exact QuintetImages." + name
                        + (" " + arguments if arguments else "") + "\n")
    for filename, parts in (("Challenge", challenge), ("Solution", solution)):
        (PAL / (filename + ".lean")).write_text(
            "\n".join(parts) + "\nend QuintetImagesChallenge\n")
    config = dict(challenge_module="QuintetImages.Challenge",
                  solution_module="QuintetImages.Solution",
                  theorem_names=["QuintetImagesChallenge." + n for n in names],
                  definition_names=[],
                  permitted_axioms=["propext", "Quot.sound", "Classical.choice"],
                  enable_nanoda=True)
    (PAL / "comparator.json").write_text(json.dumps(config, indent=2) + "\n")
    audit = ROOT / "lean/scripts/Audit.lean"
    audit.parent.mkdir(parents=True, exist_ok=True)
    audit.write_text("import QuintetImages.Witnesses\n\n" + "\n".join(
        "#print axioms QuintetImages." + n for n in names) + "\n")


if __name__ == "__main__":
    main()
