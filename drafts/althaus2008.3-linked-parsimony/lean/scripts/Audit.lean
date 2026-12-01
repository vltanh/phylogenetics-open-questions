import Lean.Elab.Command
import LinkedParsimony.Solution
import LinkedParsimony.Main

#print axioms LinkedParsimony.minimum_le
#print axioms LinkedParsimony.minimum_attained
#print axioms LinkedParsimony.le_minimum
#print axioms LinkedParsimony.minimum_congr
#print axioms LinkedParsimony.minimum_add
#print axioms LinkedParsimony.minimum_bool
#print axioms LinkedParsimony.minimum_pair
#print axioms LinkedParsimony.minimum_sum
#print axioms LinkedParsimony.column_elimination
#print axioms LinkedParsimony.finite_global_optimum
#print axioms LinkedParsimony.transform_exact
#print axioms LinkedParsimony.transform_work_exact
#print axioms LinkedParsimony.fast_step_exact
#print axioms LinkedParsimony.forward_le_trace
#print axioms LinkedParsimony.forward_attained
#print axioms LinkedParsimony.forward_characterization
#print axioms LinkedParsimony.all_histories_optimum
#print axioms LinkedParsimony.trace_lower_bound
#print axioms LinkedParsimony.safe_pruning
#print axioms LinkedParsimony.selected_parent_reaches_root
#print axioms LinkedParsimony.binary_vertex_count
#print axioms LinkedParsimony.direct_le_walk
#print axioms LinkedParsimony.subdivision_iff_triangle
#print axioms LinkedParsimony.nonmetric_subdivision_counterexample
#print axioms LinkedParsimony.message_le_cost
#print axioms LinkedParsimony.message_attained
#print axioms LinkedParsimony.message_characterization
#print axioms LinkedParsimony.walkCost_nonnegative
#print axioms LinkedParsimony.walkCost_split
#print axioms LinkedParsimony.simple_walk_replacement
#print axioms LinkedParsimony.bounded_subdivision
#print axioms LinkedParsimony.constant_padding_zero

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let modules : List Name := [`LinkedParsimony.Defs, `LinkedParsimony.Histories, `LinkedParsimony.Main, `LinkedParsimony.Minimum, `LinkedParsimony.Structure, `LinkedParsimony.Subdivision, `LinkedParsimony.Transform, `LinkedParsimony.Trees, `LinkedParsimony.Solution]
  let mut checked : Nat := 0
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if modules.contains m then
      for c in d.constNames do
        let axioms ← Lean.collectAxioms c
        unless axioms.all allowed.contains do
          throwError "{c} depends on {axioms}"
        checked := checked + 1
  unless checked > 0 do
    throwError "No declarations audited"
  logInfo m!"Audited {checked} public/private declarations."
