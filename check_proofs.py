"""Check that the named proofs of each draft use only the standard axioms.

drafts.tsv names, for each reviewed draft, the Lean modules to import and representative
declarations. For each draft this script imports the modules inside the draft's Lake project, prints
the axioms of every declaration, and fails on any axiom beyond the standard three (and the compiler's
`Lean.ofReduceBool` for the declarations checked by compiled evaluation). Build the projects first.

    python3 check_proofs.py [<directory>]
"""
import argparse
import csv
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
COMPILED = {
    "Fitch.Literal.literal_all_trees",
    "Fitch.Literal.six_state_direct",
    "WickedForests.six_upper_check",
    "WickedForests.seven_upper_check",
    "WickedForests.eight_four_cherry_upper_check",
}


def drafts():
    """The reviewed drafts of drafts.tsv, each with its modules and declarations."""
    with (ROOT / "drafts.tsv").open(newline="") as handle:
        result = {}
        for row in csv.DictReader(handle, delimiter="\t"):
            if row["Review"] == "Pending":
                continue
            name = row["Directory"]
            modules = row["Lean imports"].split()
            theorems = row["Representative Lean declarations"].split()
            if not modules or not theorems:
                raise ValueError(f"{name} has no recorded proof declarations")
            if not (ROOT / name).is_dir() or (ROOT / name).is_symlink():
                raise ValueError(f"{name} lacks a physical project directory")
            result[name] = (modules, theorems)
    return result


def check_project(name, modules, theorems):
    commands = [f"import {module}" for module in modules]
    commands.extend(f"#print axioms {theorem}" for theorem in theorems)
    with TemporaryDirectory() as temp:
        probe = Path(temp, "Review.lean")
        probe.write_text("\n".join(commands) + "\n")
        run = subprocess.run(
            ["lake", "env", "lean", str(probe)], cwd=ROOT / name,
            capture_output=True, text=True,
        )
    print(run.stdout, end="", flush=True)
    if run.returncode:
        raise RuntimeError(f"{name} failed to load: {run.stderr}")
    for theorem in theorems:
        pattern = rf"'{re.escape(theorem)}' depends on axioms:\s*\[([^\]]*)\]"
        match = re.search(pattern, run.stdout)
        if not match:
            if f"'{theorem}' does not depend on any axioms" in run.stdout:
                continue
            raise ValueError(f"Missing dependency report for {theorem}")
        actual = {axiom.strip() for axiom in match[1].split(",") if axiom.strip()}
        allowed = STANDARD | ({"Lean.ofReduceBool"} if theorem in COMPILED else set())
        if extra := actual - allowed:
            raise ValueError(f"{theorem} uses unexpected axioms: {sorted(extra)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("project", nargs="?", help="check only this draft's directory")
    args = parser.parse_args()
    projects = drafts()
    if args.project and args.project.rstrip("/") not in projects:
        parser.error(f"unknown draft {args.project!r}: not a reviewed row of drafts.tsv")
    for name in ([args.project.rstrip("/")] if args.project else projects):
        check_project(name, *projects[name])
