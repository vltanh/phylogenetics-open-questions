#!/usr/bin/env python3
"""Synchronize independent Palomar signatures; --check performs read-only parity checks."""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("bounded_powers", "height Q M B v hv hQ k"),
    ("powers_variation_product", "hG v hv k"),
    ("powers_variation_factorial", "hG v hv k"),
    ("evolve_hasDerivAt", "P v ht y"),
    ("evolve_continuous_zero", "P v y"),
    ("evolve_contDiffOn", "P v y n"),
    ("evolve_iteratedDeriv", "P v y k ht"),
    ("evolve_derivative_bound", "P hG v hv y k ht"),
    ("evolve_chapman", "P v ht hs y"),
    ("evolve_zero_future", "P v hT hzero ht y"),
    ("backward_uniqueness", "hf hcont hA hD hbound hzero"),
    ("finite_signed_injective_bounded", "P hG v hv hT hzero"),
    ("finite_signed_injective", "P hG v hT hzero"),
    ("finite_initial_laws_identifiable", "P hG v w hT heq"),
    ("initial_state_identifiable", "P hG hT heq"),
    ("distinct_initial_states_separated", "P hG hT hxz"),
    ("finite_observation_separation", "P hG hT K"),
]
DEFINITIONS = ["Packet", "evaluate", "variation", "scale", "BoundedBy", "coefficient",
               "EventGenerator", "EventGenerator.rate", "EventGenerator.row", "step",
               "powers", "Growth", "growthProduct", "derivativeScale", "Transition", "evolve"]


def main():
    check = sys.argv[1:] == ["--check"]
    assert not sys.argv[1:] or check
    source = "\n".join(p.read_text() for p in (ROOT / "BlockIndel").glob("*.lean"))
    declarations = dict(re.findall(r"(?m)^theorem (\w+)([\s\S]*?) := by", source))
    defs = (ROOT / "BlockIndel/Defs.lean").read_text()
    begin, end = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS\n"
    shared = defs[defs.index(begin):defs.index(end) + len(end)]
    fixed = re.findall(r"^(?:def|abbrev|structure)\s+([\w.]+)\b", shared, re.MULTILINE)
    assert fixed == DEFINITIONS
    header = ("namespace BlockIndelChallenge\n\nopen BlockIndel Set Filter\n"
              "open scoped Topology\n\n"
              "variable {S : Type*} [DecidableEq S] {G : EventGenerator S}\n\n")
    challenge = ("import Mathlib\n\n/-! Independent benchmark specification. Each placeholder is solved in Solution.\n"
                 "The only imported dependency is Mathlib; the project definitions are copied verbatim. -/\n\n"
                 + shared + "\n" + header)
    solution = ("import BlockIndel.Main\n\n/-! Exact Challenge targets, proved by the project library. No admissions. -/\n\n"
                + header)
    for name, args in TARGETS:
        signature = "theorem " + name + declarations[name] + " := by\n"
        challenge += signature + "  sorry\n\n"
        solution += signature + "  exact BlockIndel." + name + " " + args + "\n\n"
    comparator = {"challenge_module": "BlockIndel.Challenge",
                  "solution_module": "BlockIndel.Solution",
                  "theorem_names": ["BlockIndelChallenge." + n for n, _ in TARGETS],
                  "definition_names": [],
                  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                  "enable_nanoda": True}
    outputs = {
        "palomar/BlockIndel/Challenge.lean": challenge + "end BlockIndelChallenge\n",
        "palomar/BlockIndel/Solution.lean": solution + "end BlockIndelChallenge\n",
        "palomar/BlockIndel/comparator.json": json.dumps(comparator, indent=2) + "\n",
        "scripts/Audit.lean": "import BlockIndel.Main\n\n" +
            "\n".join("#print axioms BlockIndel." + n for n, _ in TARGETS) + "\n",
        "TARGETS.txt": "\n".join("BlockIndelChallenge." + n for n, _ in TARGETS) + "\n",
    }
    for name, content in outputs.items():
        path = ROOT / name
        if check:
            assert path.read_text() == content, name
        else:
            path.write_text(content)
    print(f"{'Checked' if check else 'Synchronized'} {len(TARGETS)} target signatures and {len(DEFINITIONS)} definitions.")


if __name__ == "__main__":
    main()
