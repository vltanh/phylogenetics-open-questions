module
public meta import Lean.Elab.Command
import all HotReplica.Bias
import all HotReplica.Cold
import all HotReplica.Combine
import all HotReplica.Defs
import all HotReplica.Hot
import all HotReplica.Products
import all HotReplica.Projection
import all HotReplica.Refresh
import all HotReplica.Scores
import all HotReplica.Tempering
import all HotReplica.Topology
import all HotReplica.Trajectories
import all HotReplica.Warm
import all HotReplica.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`HotReplica.Bias, `HotReplica.Cold, `HotReplica.Combine, `HotReplica.Defs, `HotReplica.Hot, `HotReplica.Products, `HotReplica.Projection, `HotReplica.Refresh, `HotReplica.Scores, `HotReplica.Tempering, `HotReplica.Topology, `HotReplica.Trajectories, `HotReplica.Warm, `HotReplica.Solution]
  let required : List Name := [`HotReplicaChallenge.fifteen_distinct_encodings, `HotReplicaChallenge.peak_cherries, `HotReplicaChallenge.peaks_not_adjacent, `HotReplicaChallenge.paths, `HotReplicaChallenge.temperature_resource_bound, `HotReplicaChallenge.band, `HotReplicaChallenge.tolerance, `HotReplicaChallenge.ratio, `HotReplicaChallenge.barrier, `HotReplicaChallenge.acceptance, `HotReplicaChallenge.bridge, `HotReplicaChallenge.volume, `HotReplicaChallenge.normalizer, `HotReplicaChallenge.telescope, `HotReplicaChallenge.contract, `HotReplicaChallenge.discard, `HotReplicaChallenge.proposalBound, `HotReplicaChallenge.rate, `HotReplicaChallenge.bias, `HotReplicaChallenge.shrink, `HotReplicaChallenge.erasure, `HotReplicaChallenge.upper, `HotReplicaChallenge.refresh]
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
