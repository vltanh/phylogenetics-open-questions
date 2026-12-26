module
public meta import Lean.Elab.Command
import all Polymorphism.Bounds
import all Polymorphism.Budgets
import all Polymorphism.Clock
import all Polymorphism.Cut
import all Polymorphism.Definitions
import all Polymorphism.Features
import all Polymorphism.Holding
import all Polymorphism.Jensen
import all Polymorphism.Jump
import all Polymorphism.Kernel
import all Polymorphism.Main
import all Polymorphism.Monotone
import all Polymorphism.Names
import all Polymorphism.Quadratic
import all Polymorphism.Series
import all Polymorphism.Simulation
import all Polymorphism.Tips
import all Polymorphism.Twins
import all Polymorphism.Witness
import all Polymorphism.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`Polymorphism.Bounds, `Polymorphism.Budgets, `Polymorphism.Clock, `Polymorphism.Cut, `Polymorphism.Definitions, `Polymorphism.Features, `Polymorphism.Holding, `Polymorphism.Jensen, `Polymorphism.Jump, `Polymorphism.Kernel, `Polymorphism.Main, `Polymorphism.Monotone, `Polymorphism.Names, `Polymorphism.Quadratic, `Polymorphism.Series, `Polymorphism.Simulation, `Polymorphism.Tips, `Polymorphism.Twins, `Polymorphism.Witness, `Polymorphism.Solution]
  let required : List Name := [`Polymorphism.clock_similarity_gap, `Polymorphism.depth_similarity_gap, `Polymorphism.preserve_close_pairs, `Polymorphism.linkage_preference, `Polymorphism.interval_error, `Polymorphism.uniformization_tail, `Polymorphism.mesh_maximum, `Polymorphism.time_rate_symmetry, `Polymorphism.susceptibility_symmetry]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  for name in required do
    unless env.contains name do
      throwError "Solution declaration missing"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for name in required do
    unless checked.contains name do
      throwError "Solution declaration bypassed the library axiom check"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_pr
