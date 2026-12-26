#!/usr/bin/env python3
"""Generate independent, definition-identical Palomar files. Never invokes Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["Defs", "WordLaw", "Erasure", "Deletion", "TreeDefs", "TreeColumns", "LetterMarginal", "Branching", "Main"]
DECL = re.compile(r"^(?:@\[[^\n]*\]\s*)?(theorem|lemma|def|abbrev|structure|inductive|instance|namespace|end|noncomputable section|variable|open|section)\b", re.M)


def body(module):
    s = (ROOT / f"ColumnNormalization/{module}.lean").read_text()
    s = s[s.index("namespace ColumnNormalization")+len("namespace ColumnNormalization"):]
    return s[:s.rindex("end ColumnNormalization")].strip()+"\n"


def erase_proofs(s, marker="by\n  sorry\n\n"):
    declarations = list(DECL.finditer(s))
    output, names, cursor = [], [], 0
    for i, d in enumerate(declarations):
        if d.group(1) not in {"theorem", "lemma"}:
            continue
        end = declarations[i+1].start() if i+1 < len(declarations) else len(s)
        block = s[d.start():end]
        name = re.search(r"\b(?:theorem|lemma)\s+(\w+)", block).group(1)
        proof = block.index(":=")
        output.extend((s[cursor:d.start()], block[:proof]+":= "+marker))
        names.append(name)
        cursor = end
    output.append(s[cursor:])
    return "".join(output), names


def main():
    header = "import Mathlib\n\nnoncomputable section\nopen scoped BigOperators Classical\n\nnamespace ColumnNormalizationChallenge\n"
    solution, challenge, mapping = header, header, {}
    for module in MODULES:
        s = body(module)
        holes, names = erase_proofs(s)
        prefix = f"\n/- Source module: {module}. -/\nsection {module}\n\n"
        suffix = f"\nend {module}\n"
        solution += prefix+s+suffix
        challenge += prefix+holes+suffix
        for name in names:
            assert name not in mapping, name
            mapping[name] = module
    solution += "\nend ColumnNormalizationChallenge\n"
    challenge += "\nend ColumnNormalizationChallenge\n"
    destination = ROOT / "palomar/ColumnNormalization"
    (destination / "Solution.lean").write_text(solution)
    (destination / "Challenge.lean").write_text(challenge)
    config = {"challenge_module": "ColumnNormalization.Challenge",
              "solution_module": "ColumnNormalization.Solution",
              "theorem_names": ["ColumnNormalizationChallenge."+n for n in mapping],
              "definition_names": [],
              "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
              "enable_nanoda": True}
    (destination / "comparator.json").write_text(json.dumps(config, indent=2)+"\n")
    (destination / "target_modules.json").write_text(json.dumps(mapping, indent=2)+"\n")
    (ROOT / "scripts/Audit.lean").write_text("import ColumnNormalization.Main\n\n"+
        "".join("#print axioms ColumnNormalization."+n+"\n" for n in mapping))
    print(json.dumps({"independent_targets": len(mapping), "lean_compiled": False}))


if __name__ == "__main__":
    main()
