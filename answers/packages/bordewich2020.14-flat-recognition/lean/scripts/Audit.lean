module
public meta import Lean.Elab.Command
import all FlatRecognition.Anchor
import all FlatRecognition.Bridge
import all FlatRecognition.Completion
import all FlatRecognition.Cycle
import all FlatRecognition.Defs
import all FlatRecognition.Graph
import all FlatRecognition.Links
import all FlatRecognition.Orders
import all FlatRecognition.Parity
import all FlatRecognition.Results
import all FlatRecognition.Swaps
import all FlatRecognition.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`FlatRecognition.Anchor, `FlatRecognition.Bridge, `FlatRecognition.Completion, `FlatRecognition.Cycle, `FlatRecognition.Defs, `FlatRecognition.Graph, `FlatRecognition.Links, `FlatRecognition.Orders, `FlatRecognition.Parity, `FlatRecognition.Results, `FlatRecognition.Swaps, `FlatRecognition.Solution]
  let required : List Name := [`FlatRecognitionChallenge.simultaneous_flip, `FlatRecognitionChallenge.parity_equivalence, `FlatRecognitionChallenge.orientation_count, `FlatRecognitionChallenge.geometric_bridge, `FlatRecognitionChallenge.order_certificate, `FlatRecognitionChallenge.dual_free, `FlatRecognitionChallenge.opposite_proper, `FlatRecognitionChallenge.opposite_characterization, `FlatRecognitionChallenge.graph_separation, `FlatRecognitionChallenge.separation_interval, `FlatRecognitionChallenge.anchored_graph, `FlatRecognitionChallenge.cycle_obstruction, `FlatRecognitionChallenge.radon_characterization, `FlatRecognitionChallenge.deficit_characterization, `FlatRecognitionChallenge.slash_characterization, `FlatRecognitionChallenge.normalize, `FlatRecognitionChallenge.polynomial_reduction, `FlatRecognitionChallenge.slash_obstruction, `FlatRecognitionChallenge.linked_test, `FlatRecognitionChallenge.circuit_test, `FlatRecognitionChallenge.extend_path]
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
