#!/usr/bin/env python3
"""Check the submission layout, target inventory and manuscript scope."""
import json
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
required = [
    "README.md", "RESEARCH.md", "VERIFICATION.md", "SUBMISSION.md", "LICENSE",
    "checks/sampling.py", "docs/FORMALIZATION.md", "docs/paper_routes.tsv", "docs/paper.tex", "docs/paper.pdf", "algorithm/qdc.py", "checks/verify.py",
    "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json",
    "lean/NonbinaryQDC/Defs.lean", "lean/NonbinaryQDC/Main.lean",
    "lean/palomar/NonbinaryQDC/Challenge.lean", "lean/palomar/NonbinaryQDC/Solution.lean",
    "lean/palomar/NonbinaryQDC/comparator.json", "lean/palomar/NonbinaryQDC/formalization.yaml",
    "lean/scripts/Audit.lean", "lean/scripts/sync_challenge_defs.py",
]
assert all((ROOT / p).is_file() for p in required), [p for p in required if not (ROOT / p).is_file()]
assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
assert (ROOT / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
runpy.run_path(str(ROOT / "lean/scripts/check_sources.py"), run_name="__main__")
subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_challenge_defs.py"), "--check"], check=True)
paper = (ROOT / "docs/paper.tex").read_text()
mapping = json.loads((ROOT / "lean/palomar/NonbinaryQDC/targets.json").read_text())
labels = {line.split("\t")[0] for line in (ROOT / "docs/paper_routes.tsv").read_text().splitlines()
          if line and not line.startswith("#")}
assert labels == {row["paper"] for row in mapping}
assert all(r"\label{" + label + "}" in paper for label in labels)
print("Source inventory, target signatures and paper labels agree.")
