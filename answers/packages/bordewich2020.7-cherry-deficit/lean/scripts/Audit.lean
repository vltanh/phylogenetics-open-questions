module
public meta import Lean.Elab.Command
import all CherryDeficit.Balance
import all CherryDeficit.Climb
import all CherryDeficit.Color
import all CherryDeficit.Cover
import all CherryDeficit.Dag
import all CherryDeficit.Defs
import all CherryDeficit.Donors
import all CherryDeficit.Escape
import all CherryDeficit.Expand
import all CherryDeficit.Extract
import all CherryDeficit.Family
import all CherryDeficit.Fit
import all CherryDeficit.Forced
import all CherryDeficit.Gap
import all CherryDeficit.Graph
import all CherryDeficit.Labels
import all CherryDeficit.Layout
import all CherryDeficit.Lineage
import all CherryDeficit.Mass
import all CherryDeficit.Normalize
import all CherryDeficit.Ordered
import all CherryDeficit.Pad
import all CherryDeficit.Reduce
import all CherryDeficit.Restore
import all CherryDeficit.Results
import all CherryDeficit.Rows
import all CherryDeficit.Select
import all CherryDeficit.Side
import all CherryDeficit.Sites
import all CherryDeficit.Size
import all CherryDeficit.Spare
import all CherryDeficit.Stage
import all CherryDeficit.Stamp
import all CherryDeficit.Switch
import all CherryDeficit.Tracks
import all CherryDeficit.Val
import all CherryDeficit.Wires
import all CherryDeficit.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`CherryDeficit.Balance, `CherryDeficit.Climb, `CherryDeficit.Color, `CherryDeficit.Cover, `CherryDeficit.Dag, `CherryDeficit.Defs, `CherryDeficit.Donors, `CherryDeficit.Escape, `CherryDeficit.Expand, `CherryDeficit.Extract, `CherryDeficit.Family, `CherryDeficit.Fit, `CherryDeficit.Forced, `CherryDeficit.Gap, `CherryDeficit.Graph, `CherryDeficit.Labels, `CherryDeficit.Layout, `CherryDeficit.Lineage, `CherryDeficit.Mass, `CherryDeficit.Normalize, `CherryDeficit.Ordered, `CherryDeficit.Pad, `CherryDeficit.Reduce, `CherryDeficit.Restore, `CherryDeficit.Results, `CherryDeficit.Rows, `CherryDeficit.Select, `CherryDeficit.Side, `CherryDeficit.Sites, `CherryDeficit.Size, `CherryDeficit.Spare, `CherryDeficit.Stage, `CherryDeficit.Stamp, `CherryDeficit.Switch, `CherryDeficit.Tracks, `CherryDeficit.Val, `CherryDeficit.Wires, `CherryDeficit.Solution]
  let required : List Name := [`CherryDeficitChallenge.normalize, `CherryDeficitChallenge.expand, `CherryDeficitChallenge.cherry_criterion, `CherryDeficitChallenge.cherry_count, `CherryDeficitChallenge.lineage_iff, `CherryDeficitChallenge.stage_iff, `CherryDeficitChallenge.orientation_unique, `CherryDeficitChallenge.deficit_iff, `CherryDeficitChallenge.completion_count, `CherryDeficitChallenge.display_on, `CherryDeficitChallenge.co_rows, `CherryDeficitChallenge.circuit_iff, `CherryDeficitChallenge.diagram_reduction, `CherryDeficitChallenge.binary_reduction, `CherryDeficitChallenge.output_bounds]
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
