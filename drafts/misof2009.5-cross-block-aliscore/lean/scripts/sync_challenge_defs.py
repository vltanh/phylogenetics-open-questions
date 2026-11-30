#!/usr/bin/env python3
"""Build/check independent Challenge/Solution with identical full statement text."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "palomar" / "CrossBlock"


def artifacts():
    defs = (ROOT / "CrossBlock" / "Defs.lean").read_text()
    main = (ROOT / "CrossBlock" / "Main.lean").read_text()
    body = main.split("open scoped BigOperators\n", 1)[1].rsplit("\nend CrossBlock", 1)[0]
    blocks = re.findall(r"-- BEGIN TARGET (\w+)\n(.*?)-- END TARGET", body, re.S)
    if len(blocks) != len(re.findall(r"^theorem ", main, re.M)):
        raise ValueError("Every theorem must have a target block")
    headers = []
    for name, block in blocks:
        if not re.search(r"\btheorem\s+" + name + r"\b", block):
            raise ValueError("Target marker mismatch")
        head, proof = block.split(":= by", 1)
        headers.append(f"-- BEGIN TARGET {name}\n{head}:= by\n  sorry\n-- END TARGET\n")
    prefix = defs.rsplit("\nend CrossBlock", 1)[0].replace("namespace CrossBlock\n", "namespace CrossBlockChallenge\n")
    challenge = prefix + "\n\n" + "\n".join(headers) + "\nend CrossBlockChallenge\n"
    solution = prefix + "\n\n" + body + "\nend CrossBlockChallenge\n"
    names = [name for name, _ in blocks]
    config = {"challenge_module": "CrossBlock.Challenge", "solution_module": "CrossBlock.Solution",
              "theorem_names": ["CrossBlockChallenge." + n for n in names],
              "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
              "enable_nanoda": True}
    audit = "import CrossBlock.Solution\n\n" + "\n".join("#print axioms CrossBlockChallenge." + n for n in names) + "\n"
    return {DEST / "Challenge.lean": challenge, DEST / "Solution.lean": solution,
            DEST / "comparator.json": json.dumps(config, indent=2) + "\n",
            ROOT / "scripts" / "Audit.lean": audit}, names


def check_sources(names):
    for path in [ROOT / "CrossBlock" / "Defs.lean", ROOT / "CrossBlock" / "Main.lean", DEST / "Solution.lean"]:
        source = path.read_text()
        source = re.sub(r"/-.*?-/", "", source, flags=re.S)
        source = re.sub(r"--[^\n]*", "", source)
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", source):
            raise ValueError("Forbidden proof escape in " + str(path))
    holes = re.findall(r"^  sorry$", (DEST / "Challenge.lean").read_text(), re.M)
    if len(holes) != len(names):
        raise ValueError("Unexpected Challenge hole count")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files, names = artifacts()
    for path, expected in files.items():
        if args.check:
            if not path.exists() or path.read_text() != expected:
                raise SystemExit("Out of sync: " + str(path))
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(expected)
    check_sources(names)
    print(json.dumps({"targets": len(names), "definition_copy": "identical", "proof_replay": "identical",
                      "implementation_admissions": 0, "custom_axiom_declarations": 0,
                      "lean_compiled": False}, indent=2))


if __name__ == "__main__":
    main()
