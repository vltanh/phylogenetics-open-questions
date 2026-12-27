module
public meta import Lean.Elab.Command
import all LongEdgeParsimony.Boundary
import all LongEdgeParsimony.Circle
import all LongEdgeParsimony.Color
import all LongEdgeParsimony.Component
import all LongEdgeParsimony.ComponentBlock
import all LongEdgeParsimony.ComponentLift
import all LongEdgeParsimony.ComponentMap
import all LongEdgeParsimony.ComponentPath
import all LongEdgeParsimony.Core
import all LongEdgeParsimony.Defs
import all LongEdgeParsimony.Distance
import all LongEdgeParsimony.Endpoint
import all LongEdgeParsimony.Forced
import all LongEdgeParsimony.Forest
import all LongEdgeParsimony.Guarded
import all LongEdgeParsimony.Main
import all LongEdgeParsimony.Matching
import all LongEdgeParsimony.Minimum
import all LongEdgeParsimony.PadDistance
import all LongEdgeParsimony.PadEdges
import all LongEdgeParsimony.PadMarkers
import all LongEdgeParsimony.PadPrivate
import all LongEdgeParsimony.Padded
import all LongEdgeParsimony.Path
import all LongEdgeParsimony.Prune
import all LongEdgeParsimony.Walk
import all LongEdgeParsimony.Weighted
import all LongEdgeParsimony.Solution

open Lean Elab Command

elab "#verify_parsimony" : command => do
  let env ← getEnv
  let included : List Name := [`LongEdgeParsimony.Boundary, `LongEdgeParsimony.Circle, `LongEdgeParsimony.Color, `LongEdgeParsimony.Component, `LongEdgeParsimony.ComponentBlock, `LongEdgeParsimony.ComponentLift, `LongEdgeParsimony.ComponentMap, `LongEdgeParsimony.ComponentPath, `LongEdgeParsimony.Core, `LongEdgeParsimony.Defs, `LongEdgeParsimony.Distance, `LongEdgeParsimony.Endpoint, `LongEdgeParsimony.Forced, `LongEdgeParsimony.Forest, `LongEdgeParsimony.Guarded, `LongEdgeParsimony.Main, `LongEdgeParsimony.Matching, `LongEdgeParsimony.Minimum, `LongEdgeParsimony.PadDistance, `LongEdgeParsimony.PadEdges, `LongEdgeParsimony.PadMarkers, `LongEdgeParsimony.PadPrivate, `LongEdgeParsimony.Padded, `LongEdgeParsimony.Path, `LongEdgeParsimony.Prune, `LongEdgeParsimony.Walk, `LongEdgeParsimony.Weighted, `LongEdgeParsimony.Solution]
  let required : List Name := [`LongEdgeParsimonyChallenge.guarded_scores, `LongEdgeParsimonyChallenge.boundary_identity, `LongEdgeParsimonyChallenge.private_endpoint_bound, `LongEdgeParsimonyChallenge.padded_scores, `LongEdgeParsimonyChallenge.forced_edges, `LongEdgeParsimonyChallenge.component_sum, `LongEdgeParsimonyChallenge.inversion_reachable, `LongEdgeParsimonyChallenge.adjacent_matching, `LongEdgeParsimonyChallenge.breakpoint_eq, `LongEdgeParsimonyChallenge.breakpoint_le_inversion, `LongEdgeParsimonyChallenge.guarded_distances, `LongEdgeParsimonyChallenge.vertex_count, `LongEdgeParsimonyChallenge.pad_distances, `LongEdgeParsimonyChallenge.odd_padded_scores, `LongEdgeParsimonyChallenge.unique_extension, `LongEdgeParsimonyChallenge.eligible_minima, `LongEdgeParsimonyChallenge.eligible_path, `LongEdgeParsimonyChallenge.weighted_pruning, `LongEdgeParsimonyChallenge.saturated_split]

  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      seenModules := seenModules.insert m
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for mod in included do
    unless seenModules.contains mod do
      throwError m!"Missing library or solution module {mod}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_parsimony
