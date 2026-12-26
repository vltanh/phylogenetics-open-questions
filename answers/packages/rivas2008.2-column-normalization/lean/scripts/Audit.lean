module

public meta import Lean.Elab.Command
import all ColumnNormalization.Defs
import all ColumnNormalization.WordLaw
import all ColumnNormalization.Erasure
import all ColumnNormalization.Deletion
import all ColumnNormalization.TreeDefs
import all ColumnNormalization.TreeColumns
import all ColumnNormalization.LetterMarginal
import all ColumnNormalization.Branching
import all ColumnNormalization.Main
import all ColumnNormalization.Solution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`ColumnNormalization).isPrefixOf m && m != `ColumnNormalization.Challenge then
      for c in d.constNames do
        for ax in (← liftCoreM <| Lean.collectAxioms c) do
          unless ax ∈ allowed do throwError m!"{c} depends on {ax}"
        checked := checked + 1
  unless checked > 0 do throwError "No package declarations found"
  logInfo m!"Audited {checked} declarations in the library and its Solution."
