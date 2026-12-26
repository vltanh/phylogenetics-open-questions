module

public meta import Lean.Elab.Command
import all ResistanceKalmanson.Defs
import all ResistanceKalmanson.Graph
import all ResistanceKalmanson.Forest
import all ResistanceKalmanson.Main
import all ResistanceKalmanson.Solution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`ResistanceKalmanson).isPrefixOf m && m != `ResistanceKalmanson.Challenge then
      for c in d.constNames do
        for ax in (← liftCoreM <| Lean.collectAxioms c) do
          unless ax ∈ allowed do throwError m!"{c} depends on {ax}"
        checked := checked + 1
  unless checked > 0 do throwError "No package declarations found"
  logInfo m!"Audited {checked} declarations in the library and its Solution."
