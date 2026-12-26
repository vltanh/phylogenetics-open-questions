#!/usr/bin/env python3
"""Compile the proof modules sequentially, check Challenge/Solution, audit axioms.

Run after `lake update` and `lake exe cache get` have prepared dependencies.
Unlike `lake build`, this invokes only the files belonging to this package.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

PROJECT = Path(__file__).resolve().parents[1]
MODULES = (
    "Defs", "Query", "Construction", "Count", "Dimension", "Main", "Randomized"
)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean executable (default: lean from PATH)")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error("Lean executable not found; install the pinned toolchain with elan")
    packages = PROJECT / ".lake" / "packages"
    if not packages.is_dir():
        parser.error("Dependencies missing; first run lake update and lake exe cache get")
    build = PROJECT / ".lake" / "build" / "lib" / "lean"
    env = os.environ.copy()
    paths = [build] + sorted(p / ".lake/build/lib/lean" for p in packages.iterdir() if p.is_dir())
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    subprocess.run([sys.executable, "scripts/sync_challenge_defs.py", "--check"], cwd=PROJECT, check=True)
    files = [Path("DistinctPhylogeny") / f"{name}.lean" for name in MODULES]
    files += [Path("palomar/DistinctPhylogeny") / f"{name}.lean" for name in ("Challenge", "Solution")]
    files += [Path("scripts/Audit.lean")]
    for source in files:
        print(f"Checking {source}", flush=True)
        destination = source.relative_to("palomar") if source.parts[0] == "palomar" else source
        output = build / destination.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        command = [lean, "-j", "1", "-DautoImplicit=false"]
        if source.parts[0] == "palomar":
            command += ["-R", str(PROJECT / "palomar")]
        command += ["-o", str(output), str(source)]
        result = subprocess.run(command, cwd=PROJECT, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        print(result.stdout, end="")
        if result.returncode:
            return result.returncode
        if source.name == "Audit.lean" and "sorryAx" in result.stdout:
            print("ERROR: the proved theorems depend on sorryAx", file=sys.stderr)
            return 1
    print("Verified all proof modules, Challenge, Solution, and axiom audit.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
