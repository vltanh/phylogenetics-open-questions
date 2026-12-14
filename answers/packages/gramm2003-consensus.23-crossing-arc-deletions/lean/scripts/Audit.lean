module
public meta import Lean.Elab.Command
import all CrossingDeletion.Band
import all CrossingDeletion.Collapse
import all CrossingDeletion.Cover
import all CrossingDeletion.Decisions
import all CrossingDeletion.Decode
import all CrossingDeletion.Defs
import all CrossingDeletion.Erase
import all CrossingDeletion.Halo
import all CrossingDeletion.Isolate
import all CrossingDeletion.Large
import all CrossingDeletion.Link
import all CrossingDeletion.Mixed
import all CrossingDeletion.Model
import all CrossingDeletion.Network
import all CrossingDeletion.Order
import all CrossingDeletion.Paths
import all CrossingDeletion.Pieces
import all CrossingDeletion.Pinned
import all CrossingDeletion.Prices
import all CrossingDeletion.Promises
import all CrossingDeletion.Rank
import all CrossingDeletion.Reduction
import all CrossingDeletion.Regular
import all CrossingDeletion.Relation
import all CrossingDeletion.Results
import all CrossingDeletion.Runs
import all CrossingDeletion.Select
import all CrossingDeletion.Shrink
import all CrossingDeletion.ShrinkRuns
import all CrossingDeletion.Stretch
import all CrossingDeletion.Window
import all CrossingDeletion.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`CrossingDeletion.Band, `CrossingDeletion.Collapse, `CrossingDeletion.Cover, `CrossingDeletion.Decisions, `CrossingDeletion.Decode, `CrossingDeletion.Defs, `CrossingDeletion.Erase, `CrossingDeletion.Halo, `CrossingDeletion.Isolate, `CrossingDeletion.Large, `CrossingDeletion.Link, `CrossingDeletion.Mixed, `CrossingDeletion.Model, `CrossingDeletion.Network, `CrossingDeletion.Order, `CrossingDeletion.Paths, `CrossingDeletion.Pieces, `CrossingDeletion.Pinned, `CrossingDeletion.Prices, `CrossingDeletion.Promises, `CrossingDeletion.Rank, `CrossingDeletion.Reduction, `CrossingDeletion.Regular, `CrossingDeletion.Relation, `CrossingDeletion.Results, `CrossingDeletion.Runs, `CrossingDeletion.Select, `CrossingDeletion.Shrink, `CrossingDeletion.ShrinkRuns, `CrossingDeletion.Stretch, `CrossingDeletion.Window, `CrossingDeletion.Solution]
  let required : List Name := [`CrossingDeletionChallenge.crossing_obstruction, `CrossingDeletionChallenge.mixed_correct, `CrossingDeletionChallenge.nested_leaf_charge, `CrossingDeletionChallenge.choice_count, `CrossingDeletionChallenge.cover_reduction, `CrossingDeletionChallenge.band_criterion, `CrossingDeletionChallenge.labelling_reduction, `CrossingDeletionChallenge.regular_bound, `CrossingDeletionChallenge.contracted_force, `CrossingDeletionChallenge.patch_key, `CrossingDeletionChallenge.shrink, `CrossingDeletionChallenge.blocks_bound, `CrossingDeletionChallenge.large, `CrossingDeletionChallenge.paint, `CrossingDeletionChallenge.isolate, `CrossingDeletionChallenge.majority_iff, `CrossingDeletionChallenge.combine, `CrossingDeletionChallenge.recursion_work]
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
