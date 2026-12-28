import CherryTV.Comparison
import CherryTV.Solution

#print axioms CherryTV.rootY_law
#print axioms CherryTV.unrootY_law
#print axioms CherryTV.rootP_law
#print axioms CherryTV.unrootP_law
#print axioms CherryTV.advance_mean
#print axioms CherryTV.rootP_mean
#print axioms CherryTV.unrootP_mean
#print axioms CherryTV.pda_mean_gap
#print axioms CherryTV.gradient_identity
#print axioms CherryTV.exact_distance
#print axioms CherryTV.yule_upper_bound
#print axioms CherryTV.mean_gap_le_width_tv
#print axioms CherryTV.pda_lower_bound
#print axioms CherryTV.bounds_strictly_separated
#print axioms CherryTV.cherry_tv_comparison
#print axioms CherryTV.yule_strictly_below_pda
#print axioms CherryTV.yule_epsilon_bound
#print axioms CherryTV.yule_distance_tends_to_zero

open Lean Elab Command

elab "#auditCherryTV" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`CherryTV).isPrefixOf moduleName && moduleName != `CherryTV.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditCherryTV
