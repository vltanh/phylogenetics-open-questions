module
public meta import Lean.Elab.Command
import all RankedDistance.Anchors
import all RankedDistance.Blocks
import all RankedDistance.Charge
import all RankedDistance.Choices
import all RankedDistance.Connect
import all RankedDistance.Convex
import all RankedDistance.Defs
import all RankedDistance.Departure
import all RankedDistance.Diamond
import all RankedDistance.Extend
import all RankedDistance.Fan
import all RankedDistance.Gallery
import all RankedDistance.Greedy
import all RankedDistance.Grid
import all RankedDistance.Hamming
import all RankedDistance.Isometry
import all RankedDistance.Join
import all RankedDistance.Layers
import all RankedDistance.Lower
import all RankedDistance.Mixed
import all RankedDistance.Neighbors
import all RankedDistance.Patch
import all RankedDistance.Refine
import all RankedDistance.Results
import all RankedDistance.Route
import all RankedDistance.Saturation
import all RankedDistance.Seam
import all RankedDistance.Signals
import all RankedDistance.Slice
import all RankedDistance.Stitch
import all RankedDistance.Swap
import all RankedDistance.Tests
import all RankedDistance.Threshold
import all RankedDistance.Tiles
import all RankedDistance.Trace
import all RankedDistance.Whole
import all RankedDistance.Window
import all RankedDistance.Zigzag
import all RankedDistance.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`RankedDistance.Anchors, `RankedDistance.Blocks, `RankedDistance.Charge, `RankedDistance.Choices, `RankedDistance.Connect, `RankedDistance.Convex, `RankedDistance.Defs, `RankedDistance.Departure, `RankedDistance.Diamond, `RankedDistance.Extend, `RankedDistance.Fan, `RankedDistance.Gallery, `RankedDistance.Greedy, `RankedDistance.Grid, `RankedDistance.Hamming, `RankedDistance.Isometry, `RankedDistance.Join, `RankedDistance.Layers, `RankedDistance.Lower, `RankedDistance.Mixed, `RankedDistance.Neighbors, `RankedDistance.Patch, `RankedDistance.Refine, `RankedDistance.Results, `RankedDistance.Route, `RankedDistance.Saturation, `RankedDistance.Seam, `RankedDistance.Signals, `RankedDistance.Slice, `RankedDistance.Stitch, `RankedDistance.Swap, `RankedDistance.Tests, `RankedDistance.Threshold, `RankedDistance.Tiles, `RankedDistance.Trace, `RankedDistance.Whole, `RankedDistance.Window, `RankedDistance.Zigzag, `RankedDistance.Solution]
  let required : List Name := [`RankedDistanceChallenge.exact_length, `RankedDistanceChallenge.isometry, `RankedDistanceChallenge.exit_bound, `RankedDistanceChallenge.convex, `RankedDistanceChallenge.shortest, `RankedDistanceChallenge.distance_distortion, `RankedDistanceChallenge.hamming_criterion, `RankedDistanceChallenge.forced_neighbors, `RankedDistanceChallenge.near_hamming, `RankedDistanceChallenge.local_branching, `RankedDistanceChallenge.excess_certificate]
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
