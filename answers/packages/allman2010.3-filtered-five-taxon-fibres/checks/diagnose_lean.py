#!/usr/bin/env python3
"""Collect downstream Lean diagnostics after a failed normal build.

This deliberately does not produce library artifacts. It puts the proof-module
bodies into one temporary file so Lean can report later elaboration errors even
when an earlier theorem failed. Only the normal library build, axiom audit, and
Palomar comparison are verification gates; this is a failure-triage utility.
"""

from pathlib import Path
import re
import subprocess
import tempfile


LEAN = Path(__file__).resolve().parents[1] / "lean"
MODULES = [
    "Pruning", "Coordinates", "Algebra", "Observations", "Main", "Example"
]


def main():
    imports = ["public import FilteredFibres.Defs"]
    bodies = []
    for module in MODULES:
        source = LEAN / "FilteredFibres" / f"{module}.lean"
        body = []
        for number, line in enumerate(source.read_text().splitlines(), 1):
            if line.startswith("public import "):
                if not line.startswith("public import FilteredFibres.") and line not in imports:
                    imports.append(line)
            elif line not in ("module", "@[expose] public section"):
                body.append((line, str(source.relative_to(LEAN)), number))
        bodies.append(body)

    output = ["module", ""] + imports + [
        "", "@[expose] public section", "set_option autoImplicit false",
        "set_option maxRecDepth 4096", ""
    ]
    origins = {}
    for module, body in zip(MODULES, bodies):
        output.append(f"-- Diagnostic copy of FilteredFibres/{module}.lean")
        for line, source, number in body:
            output.append(line)
            origins[len(output)] = (source, number)

    print("DIAGNOSTIC ONLY: temporary concatenation; this is not library verification.", flush=True)
    with tempfile.TemporaryDirectory(prefix="filtered-fibres-diagnostics-") as tmp:
        target = Path(tmp) / "Diagnostics.lean"
        target.write_text("\n".join(output) + "\n")
        run = subprocess.run(
            ["lake", "env", "lean", "-j1", str(target)],
            cwd=LEAN, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        )
        pattern = re.compile(re.escape(str(target)) + r":(\d+):(\d+)")

        def origin(match):
            position = origins.get(int(match.group(1)))
            if position is None:
                return match.group(0)
            return f"{position[0]}:{position[1]}:{match.group(2)} [diagnostic copy]"

        print(pattern.sub(origin, run.stdout), end="", flush=True)
        return run.returncode


if __name__ == "__main__":
    raise SystemExit(main())
