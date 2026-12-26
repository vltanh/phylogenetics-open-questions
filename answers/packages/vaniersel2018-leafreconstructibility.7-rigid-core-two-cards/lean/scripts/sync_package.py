#!/usr/bin/env python3
"""Synchronize independent primitive definitions and exact target statements.

The source check compares the definitions and statements byte for byte.
The targets state bijections and counts for the primitive model. The library
constructs the reduction and proves that its fibres have constant size.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parent.parent
ORBIT = """variable (G X : Type*) [Group G] [MulAction G X]
  [Fintype G] [Fintype X] [Fintype (OrbitSpace G X)]
"""
TARGETS = [
    ("Local", "restore_leaf", "hs h", ""),
    ("Local", "binary_inverse", "hs d", ""),
    ("Local", "simple_card_insertion", "hg hc d", ""),
    ("Full", "rigid_two_card_size_free", "hc hr hY g hG hA hB dx dy fx fy", ""),
    ("Decoration", "decoration_simple", "hc g", ""),
    ("Decoration", "decoration_rigid", "hc hr g", ""),
    ("Main", "decoration_raw_card_exists", "hc g x hx", ""),
    ("Generator", "asymmetric_generator_two_cards", "hc hr g hx hy hxy hG hA hB dx dy fx fy", ""),
    ("Generator", "asymmetric_generator_no_single_card", "hc hr g he", ""),
    ("Pairing", "regular_splice_bijection", "Core Label", ""),
    ("StubChart", "original_pairing_bijection", "Internal Label", ""),
    ("PairingCount", "marked_edge_count", "Q",
     "variable {Core Label : Type*} [LinearOrder Core] [Fintype Core] [Fintype Label]\n"),
    ("ConfigurationCount", "original_canonical_bijection", "Internal Label", ""),
    ("ConfigurationCount", "original_event_count", "Internal Label", ""),
    ("Main", "primitive_configuration_graph", "S P hE internalName", ""),
    ("Probability", "fixed_mark_hit_probability_le", "(Label := Label) Q D", ""),
    ("Probability", "joint_mark_probability_eq", "(Label := Label) D", ""),
    ("Probability", "joint_mark_probability_le", "(Label := Label) D", ""),
    ("OrbitTransfer", "stabilizer_weighted_sum", "G X f", ORBIT),
    ("OrbitTransfer", "orbit_bad_probability_identity", "G X bad", ORBIT + "variable [Nonempty X]\n"),
    ("OrbitTransfer", "orbit_bad_probability_le", "G X bad", ORBIT + "variable [Nonempty X]\n"),
    ("OrbitTransfer", "orbit_probability_tendsto_zero", "G X bad hl ha", ""),
    ("Main", "internal_vertex", "p v hv", "open Filter\nopen scoped Classical\n"),
    ("Main", "internal_iso", "hg hh hs ht", "open Filter\nopen scoped Classical\n"),
    ("Main", "network_action", "V S F hmem hc", "open Filter\nopen scoped Classical\n"),
    ("Main", "built_rigid", "h", "open Filter\nopen scoped Classical\n"),
    ("Main", "separated_reconstructs", "h", "open Filter\nopen scoped Classical\n"),
    ("Main", "distinct_reconstructs", "h", "open Filter\nopen scoped Classical\n"),
    ("Main", "frequency_mono", "F h", "open Filter\nopen scoped Classical\n"),
    ("Main", "frequency_bound", "F P", "open Filter\nopen scoped Classical\n"),
    ("Main", "distinguish_marks", "hc hd g g\x27 T ht f", "open Filter\nopen scoped Classical\n"),
    ("Main", "placement_count", "s hl", "open Filter\nopen scoped Classical\n"),
    ("Main", "correction_limit", "l", "open Filter\nopen scoped Classical\n"),
    ("Main", "fixed_leaf_limit", "S B F W a b c hc ha hb hs hl hu hn", "open Filter\nopen scoped Classical\n"),
    ("Main", "parallel_penalty", "M l hM hl", "open Filter\nopen scoped Classical\n"),
    ("Main", "joint_bound", "M l N B A T R H hM hl hn ha ht hr hh hu hd", "open Filter\nopen scoped Classical\n"),
    ("Main", "joint_limit", "M l N B A T R H K hm hr hh hp hu hd", "open Filter\nopen scoped Classical\n"),
    ("Main", "side_count", "l M hl hm", "open Filter\nopen scoped Classical\n"),
    ("Main", "joint_reconstruction", "S F D M A R H T K hm hr hh hp hu hd", "open Filter\nopen scoped Classical\n"),
]


def source(module):
    return (ROOT / "TwoCard" / f"{module}.lean").read_text()


def statement(module, name):
    match = re.search(rf"^theorem {re.escape(name)}\b([\s\S]*?) :=(?= by\b|\n)", source(module), re.M)
    if not match:
        raise ValueError(f"cannot locate {module}.{name}")
    return "theorem " + name + match.group(1) + " :="


def shared_block(module, name):
    text = source(module)
    start = f"-- BEGIN {name} SHARED DEFINITIONS\n"
    end = f"-- END {name} SHARED DEFINITIONS"
    if text.count(start) != 1 or text.count(end) != 1:
        raise ValueError(f"shared markers changed: {module}")
    return text.split(start, 1)[1].split(end, 1)[0]


def primitive_prelude():
    defs = source("Defs")
    assert defs.startswith("import Mathlib\n")
    text = defs[len("import Mathlib\n"):].strip() + "\n\n"
    text += "namespace TwoCard\nopen scoped BigOperators\n\n"
    for module, marker in [("Pairing", "PAIRING"), ("StubChart", "STUB CHART"),
                           ("PairingCount", "PAIRING COUNT"),
                           ("ConfigurationCount", "CONFIGURATION COUNT")]:
        text += shared_block(module, marker) + "\n"
    decoration = source("Decoration")
    text += decoration[decoration.index("/-- Subdivide each"):
                       decoration.index("@[simp] theorem decorate_empty")] + "\n"
    generator = source("Generator")
    text += generator[generator.index("def generatorEdges"):
                      generator.index("def orderedPair")] + "\n"
    text += shared_block("ConfigurationGraph", "CONFIGURATION GRAPH") + "\n"
    # MarkHit uses canonical representatives. Copy the exact coordinate
    # definitions and their well-formedness helpers, but no marking/count
    # theorem or reconstruction theorem. All target proofs remain absent.
    marking = source("PairingCount")
    text += "-- Coordinate-definition well-formedness helpers.\n"
    text += marking[marking.index("section Coordinates"):
                    marking.index("private def toggle")] + "end Markings\n\n"
    text += shared_block("Probability", "PROBABILITY") + "\n"
    text += shared_block("OrbitTransfer", "ORBIT") + "\n"
    for block in ("NAMES", "ROUTES", "PLACEMENTS", "RATIOS"):
        text += shared_block("Main", block) + "\n"
    text += "end TwoCard\n"
    return text


def rendered():
    challenge = "import Mathlib\n\n-- Independent Challenge from scripts/sync_package.py.\n"
    challenge += "-- BEGIN INDEPENDENT PRELUDE\n" + primitive_prelude()
    challenge += "-- END INDEPENDENT PRELUDE\n\n"
    solution = "import TwoCard.Main\n\n"
    variables = "namespace RigidCoreTwoCardsChallenge\n\nopen TwoCard\nopen scoped BigOperators\n\n"
    challenge += variables
    solution += variables
    audit = "import RigidCoreTwoCards.Solution\n\n"
    for module, name, args, context in TARGETS:
        stmt = statement(module, name)
        if name == "orbit_bad_probability_identity":
            stmt = "open scoped Classical in\n" + stmt
        for_file = "section\n" + context + "\n" + stmt
        challenge += for_file + " by\n  sorry\n\nend\n\n"
        solution += for_file + " by\n  exact TwoCard." + name + " " + args + "\n\nend\n\n"
        audit += "#print axioms TwoCard." + name + "\n#print axioms RigidCoreTwoCardsChallenge." + name + "\n"
    challenge += "end RigidCoreTwoCardsChallenge\n"
    solution += "end RigidCoreTwoCardsChallenge\n"
    config = {
        "challenge_module": "RigidCoreTwoCards.Challenge",
        "solution_module": "RigidCoreTwoCards.Solution",
        "theorem_names": ["RigidCoreTwoCardsChallenge." + name for _, name, _, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        ROOT / "palomar/RigidCoreTwoCards/Challenge.lean": challenge,
        ROOT / "palomar/RigidCoreTwoCards/Solution.lean": solution,
        ROOT / "palomar/RigidCoreTwoCards/comparator.json": json.dumps(config, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": audit,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, text in rendered().items():
        if args.check:
            if not path.exists() or path.read_text() != text:
                raise SystemExit(f"out of date: {path.relative_to(ROOT)}")
        else:
            path.write_text(text)
    print(f"{len(TARGETS)} exact statement copies and independent definitions " +
          ("checked" if args.check else "written"))


if __name__ == "__main__":
    main()
