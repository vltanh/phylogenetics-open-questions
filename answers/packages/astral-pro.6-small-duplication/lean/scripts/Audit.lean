module
public meta import Lean.Elab.Command
import all SmallDuplication.Anchors
import all SmallDuplication.Applications
import all SmallDuplication.Branch
import all SmallDuplication.Cap
import all SmallDuplication.Clade
import all SmallDuplication.Concordance
import all SmallDuplication.Decay
import all SmallDuplication.Defs
import all SmallDuplication.Fast
import all SmallDuplication.FastApplications
import all SmallDuplication.Hierarchy
import all SmallDuplication.LCA
import all SmallDuplication.LowILS
import all SmallDuplication.Main
import all SmallDuplication.Median
import all SmallDuplication.Moments
import all SmallDuplication.Ports
import all SmallDuplication.Sample
import all SmallDuplication.Score
import all SmallDuplication.Side
import all SmallDuplication.Top
import all SmallDuplication.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`SmallDuplication.Anchors, `SmallDuplication.Applications, `SmallDuplication.Branch, `SmallDuplication.Cap, `SmallDuplication.Clade, `SmallDuplication.Concordance, `SmallDuplication.Decay, `SmallDuplication.Defs, `SmallDuplication.Fast, `SmallDuplication.FastApplications, `SmallDuplication.Hierarchy, `SmallDuplication.LCA, `SmallDuplication.LowILS, `SmallDuplication.Main, `SmallDuplication.Median, `SmallDuplication.Moments, `SmallDuplication.Ports, `SmallDuplication.Sample, `SmallDuplication.Score, `SmallDuplication.Side, `SmallDuplication.Top, `SmallDuplication.Solution]
  let required : List Name := [`SmallDuplicationChallenge.lower_margin_moments, `SmallDuplicationChallenge.positive_duplication_interval, `SmallDuplicationChallenge.complete_sorting_conditioning, `SmallDuplicationChallenge.poisson_gap_expectation, `SmallDuplicationChallenge.low_ils_region_nonempty, `SmallDuplicationChallenge.sorted_split, `SmallDuplicationChallenge.sorted_margin, `SmallDuplicationChallenge.pointwise_lower_margin, `SmallDuplicationChallenge.expected_quartet_margin, `SmallDuplicationChallenge.unrestricted_failure_probability, `SmallDuplicationChallenge.restricted_failure_probability, `SmallDuplicationChallenge.low_ils_margin_moments, `SmallDuplicationChallenge.from_history_margin_moments, `SmallDuplicationChallenge.low_ils_unrestricted_failure, `SmallDuplicationChallenge.from_history_unrestricted_failure, `SmallDuplicationChallenge.low_ils_restricted_failure, `SmallDuplicationChallenge.from_history_restricted_failure]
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
