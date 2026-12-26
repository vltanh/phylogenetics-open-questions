#!/usr/bin/env python3
"""Check the submission's source structure. Does not compile or validate Lean proofs."""
import argparse
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def signature(text, name):
    start = text.index("theorem " + name)
    return re.sub(r"\s+", " ", text[start:text.index(":=", start)]).strip()


def uncomment(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path)
    args = parser.parse_args()
    subprocess.run(["python3", str(LEAN / "scripts/sync_challenge_defs.py"), "--check"], check=True)
    targets = json.loads((LEAN / "scripts/targets.json").read_text())
    palomar = LEAN / "palomar/Agglomeration"
    challenge = (palomar / "Challenge.lean").read_text()
    solution = (palomar / "Solution.lean").read_text()
    config = json.loads((palomar / "comparator.json").read_text())
    assert len(config["theorem_names"]) == len(targets)
    assert "import Agglomeration." not in challenge
    for target in targets:
        original = (LEAN / "Agglomeration" / (target["module"] + ".lean")).read_text()
        name = target["name"]
        assert signature(original, name) == signature(challenge, name) == signature(solution, name), name
        assert "AgglomerationChallenge." + name in config["theorem_names"]
    files = list((LEAN / "Agglomeration").glob("*.lean")) + [palomar / "Solution.lean"]
    for path in files:
        assert not re.search(r"\b(sorry|admit|axiom)\b", uncomment(path.read_text())), path
    assert len(re.findall(r"\bsorry\b", uncomment(challenge))) == len(targets)
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert manifest["name"] == "Agglomeration"
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    if args.schema:
        import yaml
        import jsonschema
        metadata = yaml.safe_load((palomar / "formalization.yaml").read_text())
        jsonschema.validate(metadata, json.loads(args.schema.read_text()))
        print("formalization.yaml: v0.4 schema valid")
    print(f"PASS: {len(targets)} identical target signatures; shared definitions synchronized; no implementation admissions.")
    print("Lean elaboration, kernel, comparator and axiom checks: NOT RUN.")


if __name__ == "__main__":
    main()
