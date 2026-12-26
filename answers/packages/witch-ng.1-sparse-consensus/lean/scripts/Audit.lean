module
public meta import Lean.Elab.Command
import all SparseConsensus.Defs
import all SparseConsensus.Main
import all SparseConsensus.Rounded
import all SparseConsensus.Scores
import all SparseConsensus.Ties
import all SparseConsensus.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`SparseConsensus.Defs, `SparseConsensus.Main, `SparseConsensus.Rounded, `SparseConsensus.Scores, `SparseConsensus.Ties, `SparseConsensus.Solution]
  let required : List Name := [`SparseConsensusChallenge.chain_weight_le_endpoint, `SparseConsensusChallenge.endpoint_attained, `SparseConsensusChallenge.rectangle_optimal, `SparseConsensusChallenge.sparse_dense_value, `SparseConsensusChallenge.dense_first_iff_preferred, `SparseConsensusChallenge.preferred_unique, `SparseConsensusChallenge.diagonal_guard, `SparseConsensusChallenge.up_guard, `SparseConsensusChallenge.sparse_trace_iff_dense, `SparseConsensusChallenge.sparse_trace_unique, `SparseConsensusChallenge.sparse_trace_exists, `SparseConsensusChallenge.sparse_trace_optimal, `SparseConsensusChallenge.effective_dense, `SparseConsensusChallenge.effective_endpoint, `SparseConsensusChallenge.extended_equal, `SparseConsensusChallenge.extended_diagonal, `SparseConsensusChallenge.extended_up, `SparseConsensusChallenge.extended_trace, `SparseConsensusChallenge.extended_attains, `SparseConsensusChallenge.extended_optimal, `SparseConsensusChallenge.support_bound, `SparseConsensusChallenge.trace_length, `SparseConsensusChallenge.extension_regret]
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
