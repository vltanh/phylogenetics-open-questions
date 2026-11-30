#!/usr/bin/env python3
"""Copy concrete definitions and proofs into independent Palomar modules. Never runs Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["Defs", "Probability", "Binomial", "CentralBinomial", "ShiftedBinomial",
           "WordWalk", "Main", "CountableSmoothing"]
DECL = re.compile(r"^(?:theorem|lemma|def|abbrev|structure|namespace|end|noncomputable section|variable|open|section)\b", re.M)


def body(module):
    text = (ROOT / f"IndelSpectra/{module}.lean").read_text()
    text = text[text.index("namespace IndelSpectra") + len("namespace IndelSpectra"):]
    return text[:text.rindex("end IndelSpectra")].strip() + "\n"


def challenge(text):
    declarations = list(DECL.finditer(text))
    pieces, names, cursor = [], [], 0
    for index, declaration in enumerate(declarations):
        tail = text[declaration.start():]
        match = re.match(r"(?:theorem|lemma)\s+(\w+)", tail)
        if not match:
            continue
        finish = declarations[index + 1].start() if index + 1 < len(declarations) else len(text)
        statement = text[declaration.start():finish]
        proof = statement.index(":= by")
        pieces.extend([text[cursor:declaration.start()], statement[:proof] + ":= by\n  sorry\n\n"])
        cursor = finish
        names.append(match.group(1))
    pieces.append(text[cursor:])
    return "".join(pieces), names


def main():
    header = "import Mathlib\n\nnamespace IndelSpectraChallenge\n\n"
    solution, holes, names, mapping = header, header, [], {}
    for module in MODULES:
        text = body(module)
        erased, targets = challenge(text)
        solution += f"\n/- Source module: {module}. -/\n" + text
        holes += f"\n/- Source module: {module}. -/\n" + erased
        for name in targets:
            assert name not in mapping, name
            names.append("IndelSpectraChallenge." + name)
            mapping[name] = module
    solution += "\nend IndelSpectraChallenge\n"
    holes += "\nend IndelSpectraChallenge\n"
    destination = ROOT / "palomar/IndelSpectra"
    destination.mkdir(parents=True, exist_ok=True)
    (destination / "Challenge.lean").write_text(holes)
    (destination / "Solution.lean").write_text(solution)
    config = {"challenge_module": "IndelSpectra.Challenge", "solution_module": "IndelSpectra.Solution",
              "theorem_names": names, "definition_names": [],
              "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "enable_nanoda": True}
    (destination / "comparator.json").write_text(json.dumps(config, indent=2) + "\n")
    (ROOT / "scripts/Audit.lean").write_text("import IndelSpectra.CountableSmoothing\n\n" + "".join(
        "#print axioms " + name.replace("IndelSpectraChallenge.", "IndelSpectra.") + "\n" for name in names))
    (destination / "target_modules.json").write_text(json.dumps(mapping, indent=2) + "\n")
    print(f"Generated {len(names)} independent targets with concrete copied definitions and proofs.")


if __name__ == "__main__":
    main()
