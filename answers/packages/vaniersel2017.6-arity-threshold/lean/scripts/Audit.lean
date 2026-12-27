module
public meta import Lean.Elab.Command
import all ArityThreshold.Allocation
import all ArityThreshold.Binary
import all ArityThreshold.Blocks
import all ArityThreshold.Codes
import all ArityThreshold.Cover
import all ArityThreshold.Deck
import all ArityThreshold.Defs
import all ArityThreshold.Fibre
import all ArityThreshold.Forks
import all ArityThreshold.Hull
import all ArityThreshold.Joins
import all ArityThreshold.Pair
import all ArityThreshold.Paths
import all ArityThreshold.Results
import all ArityThreshold.Retic
import all ArityThreshold.Survive
import all ArityThreshold.Trace
import all ArityThreshold.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`ArityThreshold.Allocation, `ArityThreshold.Binary, `ArityThreshold.Blocks, `ArityThreshold.Codes, `ArityThreshold.Cover, `ArityThreshold.Deck, `ArityThreshold.Defs, `ArityThreshold.Fibre, `ArityThreshold.Forks, `ArityThreshold.Hull, `ArityThreshold.Joins, `ArityThreshold.Pair, `ArityThreshold.Paths, `ArityThreshold.Results, `ArityThreshold.Retic, `ArityThreshold.Survive, `ArityThreshold.Trace, `ArityThreshold.Solution]
  let required : List Name := [`ArityThresholdChallenge.vertex_visible, `ArityThresholdChallenge.deck_bound, `ArityThresholdChallenge.fibre_exact, `ArityThresholdChallenge.property_range, `ArityThresholdChallenge.vertex_cap, `ArityThresholdChallenge.block_bound, `ArityThresholdChallenge.assembly_optimum, `ArityThresholdChallenge.no_transfer, `ArityThresholdChallenge.local_test, `ArityThresholdChallenge.all_linked, `ArityThresholdChallenge.extension_counts, `ArityThresholdChallenge.exceptional_codes, `ArityThresholdChallenge.core_maximum, `ArityThresholdChallenge.transfer_from_data, `ArityThresholdChallenge.obstruction_from_data, `ArityThresholdChallenge.cover_bound, `ArityThresholdChallenge.determines_iff, `ArityThresholdChallenge.information_gain, `ArityThresholdChallenge.marked_bound, `ArityThresholdChallenge.restriction_joins]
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
