module
public meta import Lean.Elab.Command
import all FragmentRefinement.Choice
import all FragmentRefinement.Clearance
import all FragmentRefinement.Color
import all FragmentRefinement.Criteria
import all FragmentRefinement.Defs
import all FragmentRefinement.Examples
import all FragmentRefinement.Feasible
import all FragmentRefinement.Main
import all FragmentRefinement.Noise
import all FragmentRefinement.NoiseDefs
import all FragmentRefinement.Placement
import all FragmentRefinement.Recursive
import all FragmentRefinement.Restriction
import all FragmentRefinement.Test
import all FragmentRefinement.Tree
import all FragmentRefinement.Unique
import all FragmentRefinement.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`FragmentRefinement.Choice, `FragmentRefinement.Clearance, `FragmentRefinement.Color, `FragmentRefinement.Criteria, `FragmentRefinement.Defs, `FragmentRefinement.Examples, `FragmentRefinement.Feasible, `FragmentRefinement.Main, `FragmentRefinement.Noise, `FragmentRefinement.NoiseDefs, `FragmentRefinement.Placement, `FragmentRefinement.Recursive, `FragmentRefinement.Restriction, `FragmentRefinement.Test, `FragmentRefinement.Tree, `FragmentRefinement.Unique, `FragmentRefinement.Solution]
  let required : List Name := [`FragmentRefinementChallenge.characterize_root_split, `FragmentRefinementChallenge.threshold_coloring, `FragmentRefinementChallenge.unique_root_split, `FragmentRefinementChallenge.feasible_iff, `FragmentRefinementChallenge.anchor_geometry, `FragmentRefinementChallenge.shallow_anchor_recovers, `FragmentRefinementChallenge.deeper_anchor_ambiguous, `FragmentRefinementChallenge.recursive_uniqueness, `FragmentRefinementChallenge.jc_distance_error, `FragmentRefinementChallenge.level_comparison, `FragmentRefinementChallenge.jc_uniform_tail, `FragmentRefinementChallenge.anchor_error, `FragmentRefinementChallenge.pair_error, `FragmentRefinementChallenge.probe_error, `FragmentRefinementChallenge.centroid_choice]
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
