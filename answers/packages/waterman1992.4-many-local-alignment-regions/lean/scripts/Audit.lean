module
public meta import Lean.Elab.Command
import all LocalAlignmentRegions.Anchors
import all LocalAlignmentRegions.Best
import all LocalAlignmentRegions.Blocks
import all LocalAlignmentRegions.Cells
import all LocalAlignmentRegions.Choice
import all LocalAlignmentRegions.Defs
import all LocalAlignmentRegions.Diagram
import all LocalAlignmentRegions.Distinct
import all LocalAlignmentRegions.Live
import all LocalAlignmentRegions.Main
import all LocalAlignmentRegions.Pairs
import all LocalAlignmentRegions.Ties
import all LocalAlignmentRegions.Tight
import all LocalAlignmentRegions.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`LocalAlignmentRegions.Anchors, `LocalAlignmentRegions.Best, `LocalAlignmentRegions.Blocks, `LocalAlignmentRegions.Cells, `LocalAlignmentRegions.Choice, `LocalAlignmentRegions.Defs, `LocalAlignmentRegions.Diagram, `LocalAlignmentRegions.Distinct, `LocalAlignmentRegions.Live, `LocalAlignmentRegions.Main, `LocalAlignmentRegions.Pairs, `LocalAlignmentRegions.Ties, `LocalAlignmentRegions.Tight, `LocalAlignmentRegions.Solution]
  let required : List Name := [`LocalAlignmentRegionsChallenge.compact_formula, `LocalAlignmentRegionsChallenge.every_subset_has_cell, `LocalAlignmentRegionsChallenge.openCell, `LocalAlignmentRegionsChallenge.input_lengths, `LocalAlignmentRegionsChallenge.many_cells, `LocalAlignmentRegionsChallenge.telescope, `LocalAlignmentRegionsChallenge.certified, `LocalAlignmentRegionsChallenge.potentials, `LocalAlignmentRegionsChallenge.penalize, `LocalAlignmentRegionsChallenge.recover, `LocalAlignmentRegionsChallenge.exactCell, `LocalAlignmentRegionsChallenge.closedCell, `LocalAlignmentRegionsChallenge.trimEdges, `LocalAlignmentRegionsChallenge.diagram, `LocalAlignmentRegionsChallenge.strictSummary, `LocalAlignmentRegionsChallenge.tieCells]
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
