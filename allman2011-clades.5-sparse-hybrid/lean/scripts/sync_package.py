#!/usr/bin/env python3
"""Copy challenge signatures and replay complete, standalone solution proofs."""
import argparse, json, re
from pathlib import Path
R = Path(__file__).resolve().parents[1]
MODULES = ["Sparse", "Recovery", "Moments"]

def declarations():
    out = []
    for module in MODULES:
        source = (R / "SparseClades" / (module + ".lean")).read_text()
        for m in re.finditer(r"(?m)^theorem\s+(\w+)\b", source):
            end = source.index(":=", m.end())
            header = source[m.start():end].rstrip()
            # All explicit top-level binders occur before the result-type colon.
            tail = header[len("theorem " + m[1]):]
            names, depth, start = [], 0, None
            for i, c in enumerate(tail):
                if depth == 0 and c == ":":
                    break
                if c in "([{":
                    if depth == 0:
                        start = i
                    depth += 1
                elif c in ")]}":
                    depth -= 1
                    if depth == 0 and tail[start] == "(":
                        names.extend(tail[start+1:i].split(":",1)[0].split())
            out.append((module, m[1], header, names))
    return out


def definition_inventory():
    source = (R / "SparseClades/Defs.lean").read_text()
    explicit = re.findall(r"(?m)^(?:noncomputable\s+)?def\s+(\w+)\b", source)
    structures, projections = [], []
    for match in re.finditer(r"(?m)^structure\s+(\w+)\b[^\n]*\bwhere\s*$", source):
        name = match[1]
        structures.append(name)
        for line in source[match.end():].splitlines():
            if not line.strip():
                continue
            if not line.startswith(" "):
                break
            field = re.match(r"  (\w+)\s*:", line)
            if field:
                projections.append(name + "." + field[1])
    return {"explicit_definitions": explicit, "structures": structures,
            "structure_projections": projections}


def expected():
    defs = (R / "SparseClades/Defs.lean").read_text()
    start = defs.index("open Finset")
    stop = defs.rindex("end SparseClades")
    body = defs[start:stop].strip()
    preamble = "\nnamespace SparseCladesChallenge\n\n" + body + "\n\n"
    declarations_ = declarations()
    challenge = "import Mathlib\n" + preamble
    for module, name, header, names in declarations_:
        challenge += header + " := by\n  sorry\n\n"
    challenge += "end SparseCladesChallenge\n"
    # Replay the actual proofs against the standalone definitions. In particular,
    # no theorem imported from the original nominal CladeTree structure is used.
    solution = "import Mathlib\n"
    for module in ["Defs"] + MODULES:
        source = (R / "SparseClades" / (module + ".lean")).read_text()
        source = re.sub(r"(?m)^import[^\n]*\n", "", source)
        source = re.sub(r"\bSparseClades\b", "SparseCladesChallenge", source)
        solution += "\n-- Replayed from SparseClades/" + module + ".lean.\n"
        solution += source.strip() + "\n"
    comparator = {"challenge_module": "SparseClades.Challenge", "solution_module": "SparseClades.Solution",
                  "theorem_names": ["SparseCladesChallenge." + d[1] for d in declarations_],
                  "definition_names": ["SparseCladesChallenge." + name for name in
                    definition_inventory()["explicit_definitions"] +
                    definition_inventory()["structure_projections"]], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                  "enable_nanoda": True}
    return {"Challenge.lean": challenge, "Solution.lean": solution,
            "comparator.json": json.dumps(comparator, indent=2) + "\n"}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    dest = R / "palomar/SparseClades"
    for name, text in expected().items():
        if args.check:
            assert (dest / name).read_text() == text, name
        else:
            (dest / name).write_text(text)
    inventory = definition_inventory()
    count = len(inventory["explicit_definitions"]) + len(inventory["structure_projections"])
    print(f"{len(declarations())} theorem headers and {count} compared definitions/projections synchronized; standalone proof bodies replayed")

if __name__ == "__main__": main()
