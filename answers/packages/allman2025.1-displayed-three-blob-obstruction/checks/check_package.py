#!/usr/bin/env python3
"""Compare the exported statements and rerun the exact finite certificates."""
from pathlib import Path
import json
import subprocess
import sys


root = Path(__file__).resolve().parents[1]
checks = root / "checks"
pal = root / "lean/palomar/ThreeBlob"


def read(path):
    return json.loads(path.read_text())


def run(path, *args, capture=False):
    return subprocess.run([sys.executable, "-B", str(path), *args], cwd=root, text=True,
                          check=True, capture_output=capture).stdout


if __name__ == "__main__":
    schema = ["--schema"] if "--schema" in sys.argv else []
    run(checks / "catalogue.py", *schema)
    run(root / "lean/scripts/check_package.py")
    config = read(pal / "comparator.json")
    summary = {
        "status": "passed",
        "targets": len(config["theorem_names"]),
        "definitions": "shared imports",
        "statement_headers": "identical",
        "proof_holes_outside_challenge": 0,
        "permitted_axioms": config["permitted_axioms"],
    }
    assert summary == read(checks / "package_check.json")
    report = json.loads(run(checks / "verify.py", capture=True))
    assert report == read(checks / "verification.json")
    print("PASS comparison targets and exact graph, quartet and covariance certificates")
