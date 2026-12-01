import Agglomeration.Solution
import Agglomeration.Main

/-! Enforcing dependency audit for the library and submission Solution. -/

#print axioms Agglomeration.rank_local_iff_path
#print axioms Agglomeration.prunes_iff_local
#print axioms Agglomeration.prunes_listing
#print axioms Agglomeration.mem_enumerate_iff
#print axioms Agglomeration.card_enumerate
#print axioms Agglomeration.count_eq_card
#print axioms Agglomeration.count_recurrence
#print axioms Agglomeration.tree_erase
#print axioms Agglomeration.leaf_excess
#print axioms Agglomeration.two_leaves_iff_path
#print axioms Agglomeration.path_erase
#print axioms Agglomeration.count_lower
#print axioms Agglomeration.count_path
#print axioms Agglomeration.count_eq_lower_iff_path
#print axioms Agglomeration.leaf_factor_lower
#print axioms Agglomeration.phylogenetic_minimum
#print axioms Agglomeration.source_order_iff_enumerated
open Lean Elab Command

elab "#auditAgglomeration" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`Agglomeration).isPrefixOf moduleName && moduleName != `Agglomeration.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditAgglomeration
