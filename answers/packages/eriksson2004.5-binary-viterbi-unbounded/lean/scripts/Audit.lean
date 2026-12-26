import BinaryViterbi.Solution

-- Target dependency reports and enforced whole-library/Solution audit.
#print axioms BinaryViterbiChallenge.faceBest_correct
#print axioms BinaryViterbiChallenge.complete_faceBest
#print axioms BinaryViterbiChallenge.even_values
#print axioms BinaryViterbiChallenge.gadget_values
#print axioms BinaryViterbiChallenge.construction_size
#print axioms BinaryViterbiChallenge.comb_rootedBest
#print axioms BinaryViterbiChallenge.support_formula
#print axioms BinaryViterbiChallenge.regime_correct
#print axioms BinaryViterbiChallenge.optimal_profile
#print axioms BinaryViterbiChallenge.full_unique
#print axioms BinaryViterbiChallenge.many_vertices
#print axioms BinaryViterbiChallenge.binary_vertices_unbounded

open Lean Elab Command

elab "#auditBinaryViterbi" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`BinaryViterbi).isPrefixOf moduleName && moduleName != `BinaryViterbi.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditBinaryViterbi
