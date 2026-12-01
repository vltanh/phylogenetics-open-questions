import Lean.Elab.Command
import DenseQnet.Assembly
import DenseQnet.Randomized
import DenseQnet.Solution

#print axioms DenseQnet.pairCluster_eq_minimal
#print axioms DenseQnet.every_nonsingleton_is_pair
#print axioms DenseQnet.hierarchy_recovered
#print axioms DenseQnet.endpoint_step_exact
#print axioms DenseQnet.endpoint_fold_bounds
#print axioms DenseQnet.local_order_recovery
#print axioms DenseQnet.qnet_type_count
#print axioms DenseQnet.median_decode_split
#print axioms DenseQnet.median_decode_cycle
#print axioms DenseQnet.split_projection_reads_flag
#print axioms DenseQnet.cycle_projection_reads_flag
#print axioms DenseQnet.hierarchy_assembly
#print axioms DenseQnet.reconstructed_local_orders
#print axioms DenseQnet.reconstruct_admissible
#print axioms DenseQnet.reconstruction_serialization
#print axioms DenseQnet.recognition_complete
#print axioms DenseQnet.recognition_sound
#print axioms DenseQnet.one_cell_trinet_obstruction
#print axioms DenseQnet.trace_indistinguishable
#print axioms DenseQnet.every_coordinate_required
#print axioms DenseQnet.randomized_distinct_query_lower_bound

open Lean Elab Command

elab "#auditDenseQnet" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`DenseQnet).isPrefixOf moduleName && moduleName != `DenseQnet.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let axioms ← liftCoreM <| collectAxioms declaration
        unless axioms.all (allowed.contains ·) do
          throwError m!"Unexpected axioms in {declaration}: {axioms}"
  logInfo m!"Audited {count} declarations; only the permitted standard axioms occur."

#auditDenseQnet
