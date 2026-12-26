#!/usr/bin/env python3
"""Regenerate/check independent definitions and matching Palomar targets.

The Challenge imports only the theorem-free definition modules. The Solution
imports the proof library, and both environments share the exact same definitions.
This is a text audit. It does not replace elaboration or Comparator.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
PAL = ROOT / "palomar/PIPLength"
def header(module, name):
    s = (ROOT / f"PIPLength/{module}.lean").read_text()
    pattern = re.compile(r"^theorem " + re.escape(name) + r"\b(?P<rest>.*?) := by", re.M | re.S)
    match = pattern.search(s)
    if match is None:
        raise ValueError(f"No theorem header for {module}.{name}")
    target = name.replace(".", "_")
    return target, "theorem " + target + match.group("rest")


def render():
    targets = json.loads((ROOT / "scripts/targets.json").read_text())
    challenge = "import PIPLength.AggregationDefs\n\n"
    challenge += "namespace PIPLengthChallenge\nopen PIPLength\nnoncomputable section\n\n"
    solution = "import PIPLength.Main\n\nnamespace PIPLengthChallenge\nopen PIPLength\nnoncomputable section\n\n"
    names, audit = [], ["import PIPLength.Solution", ""]
    for module, name, source in targets:
        target, head = header(module, name)
        challenge += f"/-- {source}. -/\n{head} := by\n  sorry\n\n"
        solution += f"/-- {source}. -/\n{head} := by\n  apply PIPLength.{name} <;> assumption\n\n"
        names.append("PIPLengthChallenge." + target)
        audit.append("#print axioms PIPLength." + name)
    challenge += "end\nend PIPLengthChallenge\n"
    solution += "end\nend PIPLengthChallenge\n"
    comparator = {"challenge_module": "PIPLength.Challenge", "solution_module": "PIPLength.Solution",
                  "theorem_names": names, "definition_names": [],
                  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                  "enable_nanoda": True}
    audit.append('open Lean Elab Command\n\nelab "#auditPIPLength" : command => do\n  let env ← getEnv\n  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n  let mut count : Nat := 0\n  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do\n    if (`PIPLength).isPrefixOf moduleName && moduleName != `PIPLength.Challenge then\n      for declaration in data.constNames do\n        count := count + 1\n        let dependencies ← liftCoreM <| collectAxioms declaration\n        unless dependencies.all (allowed.contains ·) do\n          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"\n  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."\n\n#auditPIPLength\n')
    return {PAL / "Challenge.lean": challenge, PAL / "Solution.lean": solution,
            PAL / "comparator.json": json.dumps(comparator, indent=2) + "\n",
            ROOT / "scripts/Audit.lean": "\n".join(audit).rstrip() + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, contents in render().items():
        if args.check:
            if not path.exists() or path.read_text() != contents:
                raise SystemExit(f"Out of sync: {path.relative_to(ROOT)}")
        else:
            path.write_text(contents)
    n = len(json.loads((ROOT / "scripts/targets.json").read_text()))
    print(f"PASS: independent definitions, {n} target signatures, comparator and enforcing audit synchronize")


if __name__ == "__main__":
    main()
