#!/usr/bin/env python3
"""Generate independent Palomar statements and proofs from the reviewed modules."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "palomar" / "LikelihoodGap"
NAMESPACE = "LikelihoodGapChallenge"


def body(path):
    text = path.read_text()
    return text.split("namespace LikelihoodGap\n", 1)[1].rsplit("end LikelihoodGap", 1)[0].strip()


def generated():
    defs = body(ROOT / "LikelihoodGap" / "Defs.lean")
    proofs = "\n\n".join(body(ROOT / "LikelihoodGap" / name) for name in ("Gap.lean", "Smoothing.lean"))
    targets = re.findall(r"-- BEGIN TARGET (\w+)\n(.*?)\n-- END TARGET \1", proofs, re.S)
    assert len(targets) == 13, len(targets)
    prelude = "import Mathlib\n\nnoncomputable section\nopen scoped BigOperators\nnamespace " + NAMESPACE + "\n\n"
    common = prelude + defs + "\n\n"
    challenge = common + "\n\n".join(block.split(" := by", 1)[0] + " := by\n  sorry" for _, block in targets)
    challenge += "\n\nend " + NAMESPACE + "\n"
    solution = common + proofs + "\n\nend " + NAMESPACE + "\n"
    names = [NAMESPACE + "." + name for name, _ in targets]
    comparator = {
        "challenge_module": "LikelihoodGap.Challenge",
        "solution_module": "LikelihoodGap.Solution",
        "theorem_names": names,
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import LikelihoodGap.Main\n\n" + "\n".join("#print axioms LikelihoodGap." + name for name, _ in targets) + "\n"
    return {
        DEST / "Challenge.lean": challenge,
        DEST / "Solution.lean": solution,
        DEST / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        ROOT / "scripts" / "Audit.lean": audit,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in generated().items():
        if args.check:
            assert path.read_text() == content, f"Generated file is stale: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print("Palomar definitions, 13 target signatures, and solution source are synchronized.")


if __name__ == "__main__":
    main()
