module
public meta import Lean.Elab.Command
import all OrderlySplits.Anchors
import all OrderlySplits.Arcs
import all OrderlySplits.Balanced
import all OrderlySplits.Characters
import all OrderlySplits.Classify
import all OrderlySplits.Closure
import all OrderlySplits.Defs
import all OrderlySplits.Depth
import all OrderlySplits.Determinant
import all OrderlySplits.Fourier
import all OrderlySplits.Grid
import all OrderlySplits.Halves
import all OrderlySplits.Invariant
import all OrderlySplits.Isolate
import all OrderlySplits.Margin
import all OrderlySplits.Nested
import all OrderlySplits.Order
import all OrderlySplits.Pair
import all OrderlySplits.Pivot
import all OrderlySplits.Probe
import all OrderlySplits.Refine
import all OrderlySplits.Restriction
import all OrderlySplits.Results
import all OrderlySplits.Rooted
import all OrderlySplits.Rotate
import all OrderlySplits.Rows
import all OrderlySplits.Score
import all OrderlySplits.Sides
import all OrderlySplits.Span
import all OrderlySplits.Star
import all OrderlySplits.Swap
import all OrderlySplits.Tips
import all OrderlySplits.Triples
import all OrderlySplits.Vertex
import all OrderlySplits.Walsh
import all OrderlySplits.Witness
import all OrderlySplits.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`OrderlySplits.Anchors, `OrderlySplits.Arcs, `OrderlySplits.Balanced, `OrderlySplits.Characters, `OrderlySplits.Classify, `OrderlySplits.Closure, `OrderlySplits.Defs, `OrderlySplits.Depth, `OrderlySplits.Determinant, `OrderlySplits.Fourier, `OrderlySplits.Grid, `OrderlySplits.Halves, `OrderlySplits.Invariant, `OrderlySplits.Isolate, `OrderlySplits.Margin, `OrderlySplits.Nested, `OrderlySplits.Order, `OrderlySplits.Pair, `OrderlySplits.Pivot, `OrderlySplits.Probe, `OrderlySplits.Refine, `OrderlySplits.Restriction, `OrderlySplits.Results, `OrderlySplits.Rooted, `OrderlySplits.Rotate, `OrderlySplits.Rows, `OrderlySplits.Score, `OrderlySplits.Sides, `OrderlySplits.Span, `OrderlySplits.Star, `OrderlySplits.Swap, `OrderlySplits.Tips, `OrderlySplits.Triples, `OrderlySplits.Vertex, `OrderlySplits.Walsh, `OrderlySplits.Witness, `OrderlySplits.Solution]
  let required : List Name := [`OrderlySplitsChallenge.circuit, `OrderlySplitsChallenge.corner_closed_circular, `OrderlySplitsChallenge.orderly_triples, `OrderlySplitsChallenge.product_bound, `OrderlySplitsChallenge.small_sides, `OrderlySplitsChallenge.quartet_span, `OrderlySplitsChallenge.bad_quartet, `OrderlySplitsChallenge.through_eleven, `OrderlySplitsChallenge.bounded_witness, `OrderlySplitsChallenge.walsh_family, `OrderlySplitsChallenge.full_classification, `OrderlySplitsChallenge.closure_test, `OrderlySplitsChallenge.balanced_triple, `OrderlySplitsChallenge.restriction_rank, `OrderlySplitsChallenge.rank_witness]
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
