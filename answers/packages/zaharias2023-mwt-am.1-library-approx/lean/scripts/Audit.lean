module
public meta import Lean.Elab.Command
import all LibraryTrace.Average
import all LibraryTrace.Bound
import all LibraryTrace.Definitions
import all LibraryTrace.Encode
import all LibraryTrace.Extend
import all LibraryTrace.Gap
import all LibraryTrace.Main
import all LibraryTrace.Marked
import all LibraryTrace.Mass
import all LibraryTrace.Pairs
import all LibraryTrace.Project
import all LibraryTrace.Round
import all LibraryTrace.Weighted
import all LibraryTrace.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`LibraryTrace.Average, `LibraryTrace.Bound, `LibraryTrace.Definitions, `LibraryTrace.Encode, `LibraryTrace.Extend, `LibraryTrace.Gap, `LibraryTrace.Main, `LibraryTrace.Marked, `LibraryTrace.Mass, `LibraryTrace.Pairs, `LibraryTrace.Project, `LibraryTrace.Round, `LibraryTrace.Weighted, `LibraryTrace.Solution]
  let required : List Name := [`LibraryTraceChallenge.greedy_average, `LibraryTraceChallenge.representative_certificate, `LibraryTraceChallenge.library_certificate, `LibraryTraceChallenge.support_bound, `LibraryTraceChallenge.bounded_representatives, `LibraryTraceChallenge.one_backbone_representation, `LibraryTraceChallenge.spaced_extension, `LibraryTraceChallenge.extend_representatives, `LibraryTraceChallenge.rounded_gap, `LibraryTraceChallenge.pair_library_representation, `LibraryTraceChallenge.marked_extension, `LibraryTraceChallenge.marked_approximation, `LibraryTraceChallenge.scaled_bounds, `LibraryTraceChallenge.weighted_certificate, `LibraryTraceChallenge.projected_optima]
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
