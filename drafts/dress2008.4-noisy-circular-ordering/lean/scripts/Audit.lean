module

public meta import Lean.Elab.Command
import all NoisyOrder.Defs
import all NoisyOrder.Main
import all NoisyOrder.Solution

#print axioms NoisyOrderChallenge.literal_breaks_eq
#print axioms NoisyOrderChallenge.regular_handshake
#print axioms NoisyOrderChallenge.circle_card
#print axioms NoisyOrderChallenge.doubleton_breaks
#print axioms NoisyOrderChallenge.shuffle_winners
#print axioms NoisyOrderChallenge.exact_score
#print axioms NoisyOrderChallenge.adjacency_score_range
#print axioms NoisyOrderChallenge.four_fifths_cutoff
#print axioms NoisyOrderChallenge.retention_iff
#print axioms NoisyOrderChallenge.strict_retention_iff
#print axioms NoisyOrderChallenge.retained_eq_inter
#print axioms NoisyOrderChallenge.retained_bound
#print axioms NoisyOrderChallenge.retains_n_iff
#print axioms NoisyOrderChallenge.hamiltonian_reduction
#print axioms NoisyOrderChallenge.row_ones_eq_degree
#print axioms NoisyOrderChallenge.cubic_encoding
#print axioms NoisyOrderChallenge.tsp_identity
#print axioms NoisyOrderChallenge.same_optimum_orders
#print axioms NoisyOrderChallenge.weighted_tsp_identity
#print axioms NoisyOrderChallenge.score_tsp_identity

open Lean Elab Command

elab "#auditNoisyOrder" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`NoisyOrder).isPrefixOf moduleName && moduleName != `NoisyOrder.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditNoisyOrder
