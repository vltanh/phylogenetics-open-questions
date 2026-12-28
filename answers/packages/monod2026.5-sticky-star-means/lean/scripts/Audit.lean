module
public meta import Lean.Elab.Command
import all StickyStar
import all StickyStar.AllCuts
import all StickyStar.Boundary
import all StickyStar.Construction
import all StickyStar.Coupons
import all StickyStar.CutDefs
import all StickyStar.Decay
import all StickyStar.Defs
import all StickyStar.Exact
import all StickyStar.Finite
import all StickyStar.Gap
import all StickyStar.Levels
import all StickyStar.Margin
import all StickyStar.Missing
import all StickyStar.Orbit
import all StickyStar.Population
import all StickyStar.Product
import all StickyStar.Sample
import all StickyStar.Sharp
import all StickyStar.Solution
import all StickyStar.Spike
import all StickyStar.SpikeDefs
import all StickyStar.Thresholds
import all StickyStar.Triangles

open Lean Elab Command

meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

meta def paperResults : List (String × Name) :=
  [("lem:triangle", ``StickyStar.oscillation_zero_iff),
   ("lem:triangle", ``StickyStar.triangles_le_support),
   ("lem:triangle", ``StickyStar.oscillation_le_triangles),
   ("lem:triangle", ``StickyStar.support_coercive),
   ("lem:triangle", ``StickyStar.sharp_triangle),
   ("lem:support", ``StickyStar.baseline_distance),
   ("lem:support", ``StickyStar.distance_support),
   ("lem:support", ``StickyStar.individual_gap),
   ("thm:robust", ``StickyStar.robust_gap),
   ("thm:robust", ``StickyStar.unique_star),
   ("thm:robust", ``StickyStar.approximate_mean_error),
   ("thm:robust", ``StickyStar.strong_gap),
   ("thm:robust", ``StickyStar.star_error),
   ("thm:construction", ``StickyStar.comb_height_root),
   ("thm:construction", ``StickyStar.comb_height_cherry),
   ("thm:construction", ``StickyStar.comb_height_interior),
   ("thm:construction", ``StickyStar.comb_height_injective),
   ("thm:construction", ``StickyStar.comb_ultrametric),
   ("thm:construction", ``StickyStar.comb_extremes),
   ("thm:construction", ``StickyStar.explicit_gap),
   ("thm:construction", ``StickyStar.explicit_unique_star),
   ("lem:orbit", ``StickyStar.frame_card),
   ("lem:orbit", ``StickyStar.frame_action_transitive),
   ("lem:orbit", ``StickyStar.frame_orbit_count),
   ("lem:orbit", ``StickyStar.local_support_sum),
   ("lem:orbit", ``StickyStar.frame_orbit_support),
   ("lem:extreme", ``StickyStar.ultrametric_max_neighbor),
   ("lem:extreme", ``StickyStar.ultrametric_extreme_frame),
   ("lem:extreme", ``StickyStar.extreme_frame_distance),
   ("lem:extreme", ``StickyStar.relabeled_extreme_square),
   ("thm:orbit", ``StickyStar.orbit_gap),
   ("thm:orbit", ``StickyStar.strong_orbit),
   ("thm:population", ``StickyStar.distance_from_star),
   ("thm:population", ``StickyStar.range_integrable),
   ("thm:population", ``StickyStar.squared_distance_integrable),
   ("thm:population", ``StickyStar.population_orbit_average),
   ("thm:population", ``StickyStar.population_baseline),
   ("thm:population", ``StickyStar.population_gap),
   ("thm:population", ``StickyStar.meanRange_positive_iff),
   ("thm:population", ``StickyStar.population_star_law),
   ("thm:population", ``StickyStar.population_unique_star),
   ("thm:population", ``StickyStar.population_approximate_bound),
   ("thm:population", ``StickyStar.strong_population),
   ("thm:population", ``StickyStar.mean_error),
   ("thm:sharp", ``StickyStar.spike_symm),
   ("thm:sharp", ``StickyStar.spike_clock),
   ("thm:sharp", ``StickyStar.spike_size),
   ("thm:sharp", ``StickyStar.spike_loss),
   ("thm:sharp", ``StickyStar.exact_spike),
   ("lem:levels", ``StickyStar.cut_suffices),
   ("lem:boundary", ``StickyStar.boundary),
   ("lem:boundary", ``StickyStar.mixed_fraction),
   ("lem:decay", ``StickyStar.decay),
   ("lem:decay", ``StickyStar.single_cut),
   ("lem:all", ``StickyStar.pack_cuts),
   ("lem:all", ``StickyStar.all_cuts),
   ("thm:risk", ``StickyStar.relabeling_bound),
   ("thm:risk", ``StickyStar.relabeling_confidence),
   ("lem:vacancy", ``StickyStar.vacancy),
   ("thm:coupons", ``StickyStar.spike_obstruction),
   ("thm:coupons", ``StickyStar.spike_failure),
   ("thm:coupons", ``StickyStar.spike_confidence)]

elab "#verify_stickystar" : command => do
  let env ← getEnv
  let included : List Name := [`StickyStar, `StickyStar.AllCuts, `StickyStar.Boundary, `StickyStar.Construction, `StickyStar.Coupons, `StickyStar.CutDefs, `StickyStar.Decay, `StickyStar.Defs, `StickyStar.Exact, `StickyStar.Finite, `StickyStar.Gap, `StickyStar.Levels, `StickyStar.Margin, `StickyStar.Missing, `StickyStar.Orbit, `StickyStar.Population, `StickyStar.Product, `StickyStar.Sample, `StickyStar.Sharp, `StickyStar.Solution, `StickyStar.Spike, `StickyStar.SpikeDefs, `StickyStar.Thresholds, `StickyStar.Triangles]
  let required : List Name := [`StickyStarChallenge.oscillation_zero_iff, `StickyStarChallenge.triangles_le_support, `StickyStarChallenge.oscillation_le_triangles, `StickyStarChallenge.support_coercive, `StickyStarChallenge.sharp_triangle, `StickyStarChallenge.baseline_distance, `StickyStarChallenge.distance_support, `StickyStarChallenge.individual_gap, `StickyStarChallenge.robust_gap, `StickyStarChallenge.unique_star, `StickyStarChallenge.approximate_mean_error, `StickyStarChallenge.strong_gap, `StickyStarChallenge.star_error, `StickyStarChallenge.comb_height_root, `StickyStarChallenge.comb_height_cherry, `StickyStarChallenge.comb_height_interior, `StickyStarChallenge.comb_height_injective, `StickyStarChallenge.comb_ultrametric, `StickyStarChallenge.comb_extremes, `StickyStarChallenge.explicit_gap, `StickyStarChallenge.explicit_unique_star, `StickyStarChallenge.frame_card, `StickyStarChallenge.frame_action_transitive, `StickyStarChallenge.frame_orbit_count, `StickyStarChallenge.local_support_sum, `StickyStarChallenge.frame_orbit_support, `StickyStarChallenge.ultrametric_max_neighbor, `StickyStarChallenge.ultrametric_extreme_frame, `StickyStarChallenge.extreme_frame_distance, `StickyStarChallenge.relabeled_extreme_square, `StickyStarChallenge.orbit_gap, `StickyStarChallenge.strong_orbit, `StickyStarChallenge.distance_from_star, `StickyStarChallenge.range_integrable, `StickyStarChallenge.squared_distance_integrable, `StickyStarChallenge.population_orbit_average, `StickyStarChallenge.population_baseline, `StickyStarChallenge.population_gap, `StickyStarChallenge.meanRange_positive_iff, `StickyStarChallenge.population_star_law, `StickyStarChallenge.population_unique_star, `StickyStarChallenge.population_approximate_bound, `StickyStarChallenge.strong_population, `StickyStarChallenge.mean_error, `StickyStarChallenge.spike_symm, `StickyStarChallenge.spike_clock, `StickyStarChallenge.spike_size, `StickyStarChallenge.spike_loss, `StickyStarChallenge.exact_spike, `StickyStarChallenge.cut_suffices, `StickyStarChallenge.boundary, `StickyStarChallenge.mixed_fraction, `StickyStarChallenge.decay, `StickyStarChallenge.single_cut, `StickyStarChallenge.pack_cuts, `StickyStarChallenge.all_cuts, `StickyStarChallenge.relabeling_bound, `StickyStarChallenge.relabeling_confidence, `StickyStarChallenge.vacancy, `StickyStarChallenge.spike_obstruction, `StickyStarChallenge.spike_failure, `StickyStarChallenge.spike_confidence]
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
  let targets : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in paperResults do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_stickystar
