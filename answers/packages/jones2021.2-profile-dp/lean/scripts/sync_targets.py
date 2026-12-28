#!/usr/bin/env python3
"""Synchronize independent Palomar targets from the public, explicit headers.

The Challenge imports only Mathlib. Its copied statement definitions do not
contain proofs of any targets. The Solution uses the actual library proofs.
This is a source transformation and does not invoke Lean.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "palomar/ProfileDP"


def generated():
    definitions = (ROOT / "ProfileDP/Defs.lean").read_text()
    definitions = definitions[definitions.index("namespace ProfileDP"):].strip()
    main = (ROOT / "ProfileDP/Main.lean").read_text()
    body = main[main.index("namespace ProfileDP"):]
    body = body.replace("namespace ProfileDP\n", "namespace ProfileDPChallenge\n\nopen ProfileDP\n", 1)
    body = body.replace("end ProfileDP\n", "end ProfileDPChallenge\n")
    matches = list(re.finditer(r"(?m)^theorem\s+(cert_\w+)\b", body))
    headers = []
    for i, match in enumerate(matches):
        segment = body[match.start():matches[i + 1].start() if i + 1 < len(matches) else body.rfind("\nend\n")]
        header = segment.split(":= by", 1)[0].rstrip()
        if ":= by" not in segment:
            raise ValueError(f"Expected explicit proof body for {match.group(1)}")
        headers.append(header + " := by\n  sorry\n")
    challenge = (
        "import Mathlib\n\n"
        "/-! Independent target statements. The target holes are intentional.\n"
        "No project proof module is imported. -/\n\n"
        "-- BEGIN SHARED DEFINITIONS\n" + definitions + "\n"
        "-- END SHARED DEFINITIONS\n\n"
        "namespace ProfileDPChallenge\n\nopen ProfileDP\nnoncomputable section\n\nopen scoped Classical\n\n"
        + "\n".join(headers) + "\nend\nend ProfileDPChallenge\n"
    )
    solution = "import ProfileDP.Main\n\n/-! Exact target headers and supplied library proofs. -/\n" + body
    names = ["ProfileDPChallenge." + match.group(1) for match in matches]
    config = {"challenge_module": "ProfileDP.Challenge", "solution_module": "ProfileDP.Solution",
              "theorem_names": names, "definition_names": [],
              "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "enable_nanoda": True}
    return {"Challenge.lean": challenge, "Solution.lean": solution,
            "comparator.json": json.dumps(config, indent=2) + "\n"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    files = generated()
    for name, text in files.items():
        path = OUT / name
        if args.check:
            if path.read_text() != text:
                raise SystemExit(f"Stale or mismatched target file: {name}")
        else:
            path.write_text(text)
    print(json.dumps({"status": "passed", "target_count": len(json.loads(files["comparator.json"])["theorem_names"]),
                      "scope": "exact source synchronization; no Lean execution"}))
