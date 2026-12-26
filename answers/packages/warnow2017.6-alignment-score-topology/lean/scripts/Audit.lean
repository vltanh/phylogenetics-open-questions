module
public meta import Lean.Elab.Command
import all AlignmentScores.Block
import all AlignmentScores.Certificate
import all AlignmentScores.Construction
import all AlignmentScores.Defs
import all AlignmentScores.JC
import all AlignmentScores.JCConstant
import all AlignmentScores.JCDefs
import all AlignmentScores.JCLower
import all AlignmentScores.JCScale
import all AlignmentScores.JCUpper
import all AlignmentScores.Limits
import all AlignmentScores.Main
import all AlignmentScores.Padding
import all AlignmentScores.Parsimony
import all AlignmentScores.Shift
import all AlignmentScores.Signal
import all AlignmentScores.Split
import all AlignmentScores.Topology
import all AlignmentScores.Transfer
import all AlignmentScores.Triangle
import all AlignmentScores.TriangleCard
import all AlignmentScores.TriangleWidth
import all AlignmentScores.Solution

open Lean Elab Command

elab "#verify_alignment" : command => do
  let env ← getEnv
  let included : List Name := [`AlignmentScores.Block, `AlignmentScores.Certificate, `AlignmentScores.Construction, `AlignmentScores.Defs, `AlignmentScores.JC, `AlignmentScores.JCConstant, `AlignmentScores.JCDefs, `AlignmentScores.JCLower, `AlignmentScores.JCScale, `AlignmentScores.JCUpper, `AlignmentScores.Limits, `AlignmentScores.Main, `AlignmentScores.Padding, `AlignmentScores.Parsimony, `AlignmentScores.Shift, `AlignmentScores.Signal, `AlignmentScores.Split, `AlignmentScores.Topology, `AlignmentScores.Transfer, `AlignmentScores.Triangle, `AlignmentScores.TriangleCard, `AlignmentScores.TriangleWidth, `AlignmentScores.Solution]
  let required : List Name := [`AlignmentScores.score_triangle, `AlignmentScores.score_topology_construction, `AlignmentScores.constant_parsimony, `AlignmentScores.constant_padding_likelihood, `AlignmentScores.split_error_bound, `AlignmentScores.pair_card, `AlignmentScores.single_outlier, `AlignmentScores.candidate_bounds, `AlignmentScores.precision_dev, `AlignmentScores.missing_edge, `AlignmentScores.binary_miss, `AlignmentScores.simultaneous_construction, `AlignmentScores.constant_padding_bound, `AlignmentScores.support_lower, `AlignmentScores.missed_count, `AlignmentScores.missed_internal, `AlignmentScores.certified_topology, `AlignmentScores.uniform_construction]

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

#verify_alignment
