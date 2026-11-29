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
  let prefixes : List Name := [NAMES]
  for (n, info) in env.constants.toList do
    if prefixes.any (fun baseName => baseName.isPrefixOf n) then
      match info with
      | .defnInfo d =>
        let item := Json.mkObj [("name", toJson d.name.toString),
          ("type", toJson (reprStr d.type)), ("value", toJson (reprStr d.value))]
        logInfo m!"DUMP {item.compress}"
      | _ => pure ()
""".replace("NAMES", ", ".join("`BlobQueries." + name for name in NAMES))

NORMALIZER = r"""
open Lean Elab Command

private meta partial def diagnosticLevelScopes : Level → Level
  | .succ u => .succ (diagnosticLevelScopes u)
  | .max u v => .max (diagnosticLevelScopes u) (diagnosticLevelScopes v)
  | .imax u v => .imax (diagnosticLevelScopes u) (diagnosticLevelScopes v)
  | .param n => .param n.eraseMacroScopes
  | u => u

private meta partial def diagnosticBinderScopes : Expr → Expr
  | .lam n t b bi => .lam n.eraseMacroScopes
      (diagnosticBinderScopes t) (diagnosticBinderScopes b) bi
  | .forallE n t b bi => .forallE n.eraseMacroScopes
      (diagnosticBinderScopes t) (diagnosticBinderScopes b) bi
  | .letE n t v b nondep => .letE n.eraseMacroScopes
      (diagnosticBinderScopes t) (diagnosticBinderScopes v)
      (diagnosticBinderScopes b) nondep
  | .app f a => .app (diagnosticBinderScopes f) (diagnosticBinderScopes a)
  | .mdata d e => .mdata d (diagnosticBinderScopes e)
  | .proj n i e => .proj n i (diagnosticBinderScopes e)
  | .sort u => .sort (diagnosticLevelScopes u)
  | .const n us => .const n (us.map diagnosticLevelScopes)
  | e => e
"""
CI_BODY = BODY.replace(
    "let prefixes : List Name := [" + ", ".join("`BlobQueries." + name for name in NAMES) + "]",
    "let prefixes : List Name := [`BlobQueries]",
).replace(
    '("value", toJson (reprStr d.value))',
    '("value", toJson (reprStr d.value)), '
    '("binderErasedType", toJson (reprStr (diagnosticBinderScopes d.type))), '
    '("binderErasedValue", toJson (reprStr (diagnosticBinderScopes d.value)))',
)


def main():
    dumps = {}
    with tempfile.TemporaryDirectory(prefix="blobqueries-definitions-") as temp:
        for name in ("Challenge", "Solution"):
            path = Path(temp) / f"Dump{name}.lean"
            path.write_text("module\npublic meta import Lean.Elab.Command\n"
                            f"import all BlobQueries.{name}\n" + NORMALIZER + CI_BODY)
            result = subprocess.run(["lake", "env", "lean", str(path)],
                                    check=True, capture_output=True, text=True)
            data = {}
            for line in result.stdout.splitlines():
                if "DUMP " in line:
                    item = json.loads(line.split("DUMP ", 1)[1])
                    data[item.pop("name")] = item
            assert {"BlobQueries." + n for n in NAMES + ["totalCalls"]} <= data.keys(), result.stdout
            dumps[name] = data
    common = dumps["Challenge"].keys() & dumps["Solution"].keys()
    print(f"Comparing {len(common)} common definitions and helpers; constant names are preserved.")
    differences = 0
    for name in sorted(common):
        for field in ("binderErasedType", "binderErasedValue"):
            a, b = dumps["Challenge"][name][field], dumps["Solution"][name][field]
            if a != b:
                differences += 1
                print(f"NON-HYGIENE DIFFERENCE: {name} {field}")
                print("\n".join(difflib.unified_diff(a.splitlines(), b.splitlines(),
                      fromfile="Challenge", tofile="Solution", lineterm="")))
    print(f"Found {differences} non-hygiene differences; sandboxed Comparator remains the gate.")


if __name__ == "__main__":
    main()
