import Lean.Elab.Command
import FourLeaf.Defs
import FourLeaf.Smoothing
import FourLeaf.Counting
import FourLeaf.Complete
import FourLeaf.Main
import FourLeaf.Solution

#print axioms FourLeaf.rootAlloc_eq_cross
#print axioms FourLeafChallenge.rootAlloc_eq_cross
#print axioms FourLeaf.cubic_nonnegative
#print axioms FourLeafChallenge.cubic_nonnegative
#print axioms FourLeaf.universal_quartic
#print axioms FourLeafChallenge.universal_quartic
#print axioms FourLeaf.four_quartic
#print axioms FourLeafChallenge.four_quartic
#print axioms FourLeaf.universal_zero_support
#print axioms FourLeafChallenge.universal_zero_support
#print axioms FourLeaf.four_zero_support
#print axioms FourLeafChallenge.four_zero_support
#print axioms FourLeaf.deficit_node
#print axioms FourLeafChallenge.deficit_node
#print axioms FourLeaf.finite_universal_bound
#print axioms FourLeafChallenge.finite_universal_bound
#print axioms FourLeaf.finite_four_bound
#print axioms FourLeafChallenge.finite_four_bound
#print axioms FourLeaf.complete_four_count
#print axioms FourLeafChallenge.complete_four_count
#print axioms FourLeaf.complete_five_count
#print axioms FourLeafChallenge.complete_five_count
#print axioms FourLeaf.complete_four_limit
#print axioms FourLeafChallenge.complete_four_limit
#print axioms FourLeaf.complete_five_limit
#print axioms FourLeafChallenge.complete_five_limit
#print axioms FourLeaf.inducibility_four
#print axioms FourLeafChallenge.inducibility_four
#print axioms FourLeaf.inducibility_ge_five
#print axioms FourLeafChallenge.inducibility_ge_five
#print axioms FourLeaf.unbounded_inducibility
#print axioms FourLeafChallenge.unbounded_inducibility

open Lean Elab Command

elab "#auditFourLeaf" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`FourLeaf).isPrefixOf moduleName && moduleName != `FourLeaf.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditFourLeaf
