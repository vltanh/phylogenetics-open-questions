import Lean.Elab.Command
import UltrametricPAM.Defs
import UltrametricPAM.Exchange
import UltrametricPAM.Metric
import UltrametricPAM.Placements
import UltrametricPAM.Solution

/-! Fail if any library or Solution declaration uses an axiom outside the standard
three. The independent Challenge is deliberately not imported. These libraries use
legacy imports, which retain proof bodies for the dependency traversal. -/
open Lean Elab Command

namespace UltrametricPAMAudit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def mainResults : List Name :=
  [``UltrametricPAM.adcl_global_gap,
   ``UltrametricPAM.adcl_local_is_global,
   ``UltrametricPAM.adcl_global_gap_card,
   ``UltrametricPAM.nearest_spec,
   ``UltrametricPAM.coverage_identity,
   ``UltrametricPAM.coverage_nonnegative,
   ``UltrametricPAM.surplus_transfer,
   ``UltrametricPAM.balanced_exchange,
   ``UltrametricPAM.local_global_gap,
   ``UltrametricPAM.perturbed_global_gap,
   ``UltrametricPAM.leafDistance_ultra,
   ``UltrametricPAM.clipHeights_bound,
   ``UltrametricPAM.leafDistance_clip,
   ``UltrametricPAM.placementDistance_eq_clip,
   ``UltrametricPAM.placementDistance_nonnegative,
   ``UltrametricPAM.placementDistance_anchor_invariant,
   ``UltrametricPAM.placementNearest_spec,
   ``UltrametricPAM.layerCost_eq_minima,
   ``UltrametricPAM.placementWeights_nonnegative,
   ``UltrametricPAM.placement_coverage_identity,
   ``UltrametricPAM.placement_global_gap,
   ``UltrametricPAM.placement_local_is_global,
   ``UltrametricPAM.placement_global_gap_card,
   ``UltrametricPAM.placement_perturbed_global_gap]

meta def solutionResults : List Name :=
  [``UltrametricPAMChallenge.adcl_global_gap,
   ``UltrametricPAMChallenge.adcl_local_is_global,
   ``UltrametricPAMChallenge.adcl_global_gap_card,
   ``UltrametricPAMChallenge.nearest_spec,
   ``UltrametricPAMChallenge.coverage_identity,
   ``UltrametricPAMChallenge.coverage_nonnegative,
   ``UltrametricPAMChallenge.surplus_transfer,
   ``UltrametricPAMChallenge.balanced_exchange,
   ``UltrametricPAMChallenge.local_global_gap,
   ``UltrametricPAMChallenge.perturbed_global_gap,
   ``UltrametricPAMChallenge.leafDistance_ultra,
   ``UltrametricPAMChallenge.leafDistance_clip,
   ``UltrametricPAMChallenge.placementDistance_eq_clip,
   ``UltrametricPAMChallenge.placementDistance_anchor_invariant,
   ``UltrametricPAMChallenge.placementNearest_spec,
   ``UltrametricPAMChallenge.layerCost_eq_minima,
   ``UltrametricPAMChallenge.placementWeights_nonnegative,
   ``UltrametricPAMChallenge.placement_coverage_identity,
   ``UltrametricPAMChallenge.placement_global_gap,
   ``UltrametricPAMChallenge.placement_local_is_global,
   ``UltrametricPAMChallenge.placement_global_gap_card,
   ``UltrametricPAMChallenge.placement_perturbed_global_gap]

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut out : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`UltrametricPAM).isPrefixOf m && m != `UltrametricPAM.Challenge then
      for c in d.constNames do
        out := out.insert c
  return out

elab "#audit_pam" : command => do
  let env ← getEnv
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  for n in mainResults ++ solutionResults do
    unless (env.find? n).isSome do
      throwError m!"Audit target is missing: {n}"
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  for n in library do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  unless bad.isEmpty do
    throwError m!"Non-standard axioms used by: {bad}"
  logInfo m!"Axiom audit passed for {library.size} library declarations and all {mainResults.length + solutionResults.length} named targets."

end UltrametricPAMAudit

#audit_pam
