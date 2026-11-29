#!/usr/bin/env python3
"""Diagnose independent copied definitions without relaxing Comparator."""

from pathlib import Path
import difflib
import json
import subprocess
import tempfile


NAMES = [
    "programClassify", "programSelect", "programTournament", "abstractInterface",
    "programLocal", "programRun", "quartetSideTests", "expansionLoad",
    "ExpansionLoads", "programExpansion", "programInsertion", "programReconstruct",
    "programReconstruction", "limitProgram", "decodeEqualities", "exactCF",
    "thresholdCF", "CFSeparated", "eventMass", "empiricalCF",
]
BODY = r"""
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for n in [NAMES] do
    match env.find? n with
    | some (.defnInfo d) =>
      let item := Json.mkObj [("name", toJson d.name.toString),
        ("type", toJson (reprStr d.type)), ("value", toJson (reprStr d.value))]
      logInfo m!"DUMP {item.compress}"
    | _ => throwError m!"Missing definition: {n}"
""".replace("NAMES", ", ".join("`BlobQueries." + name for name in NAMES))


def main():
    dumps = {}
    with tempfile.TemporaryDirectory(prefix="blobqueries-definitions-") as temp:
        for name in ("Challenge", "Solution"):
            path = Path(temp) / f"Dump{name}.lean"
            path.write_text("module\npublic meta import Lean.Elab.Command\n"
                            f"import all BlobQueries.{name}\n" + BODY)
            result = subprocess.run(["lake", "env", "lean", str(path)],
                                    check=True, capture_output=True, text=True)
            data = {}
            for line in result.stdout.splitlines():
                if "DUMP " in line:
                    item = json.loads(line.split("DUMP ", 1)[1])
                    data[item.pop("name")] = item
            assert len(data) == len(NAMES), result.stdout
            dumps[name] = data
    for name in dumps["Challenge"]:
        for field in ("type", "value"):
            a, b = dumps["Challenge"][name][field], dumps["Solution"][name][field]
            if a != b:
                print(f"RAW DIFFERENCE: {name} {field}")
                print("\n".join(difflib.unified_diff(a.splitlines(), b.splitlines(),
                      fromfile="Challenge", tofile="Solution", lineterm="")))
    print("Raw-definition diagnostic complete; sandboxed Comparator remains the gate.")


if __name__ == "__main__":
    main()
