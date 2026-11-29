#!/usr/bin/env python3
"""Print raw declaration data in the two independent Palomar environments.

Run only to diagnose a Comparator mismatch. This does not modify definitions or
relax the comparison: the ordinary sandboxed Comparator remains the final check.
"""

from pathlib import Path
import subprocess
import tempfile


BODY = r"""
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for n in [`RootBlob.familyKernel, `RootBlob.GenealogyFamily,
      `RootBlob.GenealogyLaw.kernel, `RootBlob.mixtureKernel] do
    match env.find? n with
    | some (.defnInfo d) =>
      let hints := match d.hints with
        | .opaque => "opaque"
        | .abbrev => "abbrev"
        | .regular h => s!"regular {h}"
      logInfo m!"DECL {d.name}; levels={d.levelParams}; hints={hints}; safety={repr d.safety}; all={d.all}"
      logInfo m!"TYPE-AST {repr d.type}"
      logInfo m!"VALUE-AST {repr d.value}"
    | some _ => logInfo m!"Not a definition: {n}"
    | none => throwError m!"Missing definition: {n}"
"""


def main():
    with tempfile.TemporaryDirectory(prefix="rootblob-definitions-") as temp:
        for name in ("Challenge", "Solution"):
            path = Path(temp) / f"Dump{name}.lean"
            path.write_text(
                "module\npublic meta import Lean.Elab.Command\n"
                f"import all RootBlob.{name}\n" + BODY,
                encoding="utf-8",
            )
            print(f"=== Independent {name} environment ===", flush=True)
            subprocess.run(["lake", "env", "lean", str(path)], check=True)


if __name__ == "__main__":
    main()
