module
public meta import Lean.Elab.Command
import all ShortTBR.Bands
import all ShortTBR.Concentration
import all ShortTBR.Corners
import all ShortTBR.Double
import all ShortTBR.Draw
import all ShortTBR.Envelope
import all ShortTBR.Equal
import all ShortTBR.First
import all ShortTBR.Folds
import all ShortTBR.Front
import all ShortTBR.Gain
import all ShortTBR.Gates
import all ShortTBR.Graph
import all ShortTBR.Law
import all ShortTBR.Limits
import all ShortTBR.Margin
import all ShortTBR.Message
import all ShortTBR.Model
import all ShortTBR.Moments
import all ShortTBR.Perfect
import all ShortTBR.Results
import all ShortTBR.Route
import all ShortTBR.Sharp
import all ShortTBR.Small
import all ShortTBR.Tail
import all ShortTBR.Threshold
import all ShortTBR.Triangle
import all ShortTBR.Uniform
import all ShortTBR.Updates
import all ShortTBR.Vertices
import all ShortTBR.Words
import all ShortTBR.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`ShortTBR.Bands, `ShortTBR.Concentration, `ShortTBR.Corners, `ShortTBR.Double, `ShortTBR.Draw, `ShortTBR.Envelope, `ShortTBR.Equal, `ShortTBR.First, `ShortTBR.Folds, `ShortTBR.Front, `ShortTBR.Gain, `ShortTBR.Gates, `ShortTBR.Graph, `ShortTBR.Law, `ShortTBR.Limits, `ShortTBR.Margin, `ShortTBR.Message, `ShortTBR.Model, `ShortTBR.Moments, `ShortTBR.Perfect, `ShortTBR.Results, `ShortTBR.Route, `ShortTBR.Sharp, `ShortTBR.Small, `ShortTBR.Tail, `ShortTBR.Threshold, `ShortTBR.Triangle, `ShortTBR.Uniform, `ShortTBR.Updates, `ShortTBR.Vertices, `ShortTBR.Words, `ShortTBR.Solution]
  let required : List Name := [`ShortTBRChallenge.pointwise_change, `ShortTBRChallenge.short_edges, `ShortTBRChallenge.equal_graph, `ShortTBRChallenge.unequal_graph, `ShortTBRChallenge.path_identity, `ShortTBRChallenge.word_min, `ShortTBRChallenge.strict_gap, `ShortTBRChallenge.strict_graph, `ShortTBRChallenge.witness_gap, `ShortTBRChallenge.transition, `ShortTBRChallenge.site_tail, `ShortTBRChallenge.graph_tail, `ShortTBRChallenge.uniform_gap, `ShortTBRChallenge.counterexample]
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
