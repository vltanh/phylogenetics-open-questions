module

public meta import Lean.Elab.Command
import all HammingPartitions.Anchor
import all HammingPartitions.Decision
import all HammingPartitions.Identification
import all HammingPartitions.Internal
import all HammingPartitions.Masks
import all HammingPartitions.Minimax
import all HammingPartitions.Model
import all HammingPartitions.Packing
import all HammingPartitions.Paths
import all HammingPartitions.Probability
import all HammingPartitions.Product
import all HammingPartitions.Rate
import all HammingPartitions.Results
import all HammingPartitions.Risk
import all HammingPartitions.Sites
import all HammingPartitions.Solution
import all HammingPartitions.Spread
import all HammingPartitions.Tree
import all HammingPartitions.TreeModel

/-! Inspect every local declaration, including auxiliary and private declarations. -/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`HammingPartitions).isPrefixOf m

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  unless bad.isEmpty do
    throwError m!"nonstandard axioms used by {bad}"
  logInfo "Library and solution use only the standard axioms."

end Audit

#audit

#print axioms HammingPartitionsChallenge.hamming_identifies_partitions
#print axioms HammingPartitionsChallenge.local_obstruction
#print axioms HammingPartitionsChallenge.test_bound
#print axioms HammingPartitionsChallenge.orbit_likelihood
#print axioms HammingPartitionsChallenge.hamming_risk_transfer
#print axioms HammingPartitionsChallenge.randomized_span_rigidity
#print axioms HammingPartitionsChallenge.hamming_decoder_probability
#print axioms HammingPartitionsChallenge.hamming_experiment
#print axioms HammingPartitionsChallenge.iid_experiment
#print axioms HammingPartitionsChallenge.mask_independence
#print axioms HammingPartitionsChallenge.symmetric_tree
#print axioms HammingPartitionsChallenge.tree_experiment
#print axioms HammingPartitionsChallenge.hard_prior
#print axioms HammingPartitionsChallenge.amplify
#print axioms HammingPartitionsChallenge.anchor_simulation
#print axioms HammingPartitionsChallenge.pendant_paths
#print axioms HammingPartitionsChallenge.parent_paths
#print axioms HammingPartitionsChallenge.error_exponential
#print axioms HammingPartitionsChallenge.scaffold_length
#print axioms HammingPartitionsChallenge.confidence_amplification
#print axioms HammingPartitionsChallenge.internal_experiment
