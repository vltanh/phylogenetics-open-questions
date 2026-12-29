module

public meta import Lean.Elab.Command
import all DegreeFive.Defs
import all DegreeFive.Hull
import all DegreeFive.Residual
import all DegreeFive.Signatures
import all DegreeFive.Count
import all DegreeFive.Sauer
import all DegreeFive.Colorings
import all DegreeFive.Solution

#print axioms DegreeFive.pair_generated
#print axioms DegreeFive.cluster_count
#print axioms DegreeFive.cube_classification
#print axioms DegreeFive.crossing_residual_classification
#print axioms DegreeFive.residual_entries_count
#print axioms DegreeFive.two_child_signature
#print axioms DegreeFive.decomposition_signature
#print axioms DegreeFive.enumeration_exact
#print axioms DegreeFive.decomposition_count
#print axioms DegreeFive.degree_five_decompositions
#print axioms DegreeFive.degree_five_budget
#print axioms DegreeFive.degree_exponent
#print axioms DegreeFive.strict_scope_example
#print axioms DegreeFive.multiclass_sauer
#print axioms DegreeFive.cube_label_degree
#print axioms DegreeFive.weak_hierarchy_ndim
#print axioms DegreeFive.coloring_count
#print axioms DegreeFive.all_degree_decomposition_count
#print axioms DegreeFive.weak_trace
#print axioms DegreeFive.prefix_step_exact
#print axioms DegreeFive.prefix_enum_exact
#print axioms DegreeFive.colored_enumeration_exact
#print axioms DegreeFive.prefix_count
#print axioms DegreeFive.weak_iff_pair_closure

open Lean Elab Command

elab "#auditDegreeFive" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`DegreeFive).isPrefixOf moduleName && moduleName != `DegreeFive.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditDegreeFive
