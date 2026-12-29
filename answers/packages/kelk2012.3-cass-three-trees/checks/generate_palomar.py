"""Regenerate or compare the statements exported to Comparator."""

import argparse
import json
import re
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
PROOF = LEAN / "CassThreeTrees"
OUTPUT = LEAN / "palomar" / "CassThreeTrees"
MAP = Path(__file__).with_name("target-map.json")


def signatures():
    for item in json.loads(MAP.read_text()):
        text = (PROOF / (item["module"] + ".lean")).read_text()
        source = item["source"]
        decl = re.search(
            r"^(?:@\[simp\] )?(?:theorem|lemma) " + re.escape(source) + r"\b",
            text,
            re.MULTILINE,
        )
        statement = re.split(r" :=(?: by\b|\n)", text[decl.end() :], maxsplit=1)[
            0
        ].rstrip()
        assert "\ntheorem" not in statement
        if source in ("representing_block", "at_least_three"):
            statement = (
                " {G : Digraph} {S : Finset Nat} {r : Nat} {L : Taxon → Nat}\n   "
                + statement
            )
        yield item, statement


def statement_model():
    model = (PROOF / "Defs.lean").read_text()
    return model.rsplit("end CassThreeTrees", 1)[0]


def generated():
    items = list(signatures())
    code = statement_model() + "open Finset\nset_option warningAsError false\n\n"
    for item, statement in items:
        code += "theorem " + item["target"] + statement + " := by\n  sorry\n\n"
    yield OUTPUT / "Challenge.lean", code + "end CassThreeTrees\n"
    yield OUTPUT / "Solution.lean", "module\n\npublic import CassThreeTrees\n"
    cfg = {
        "challenge_module": "CassThreeTrees.Challenge",
        "solution_module": "CassThreeTrees.Solution",
        "theorem_names": ["CassThreeTrees." + x["target"] for x, _ in items],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    yield OUTPUT / "comparator.json", json.dumps(cfg, indent=2) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    options = parser.parse_args()
    for path, source in generated():
        if options.check:
            assert path.read_text() == source, path
        else:
            path.write_text(source)
