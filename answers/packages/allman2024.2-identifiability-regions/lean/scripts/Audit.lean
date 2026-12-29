module
public meta import Lean.Elab.Command
import all TriangleRegions
import all TriangleRegions.Attainment
import all TriangleRegions.BoundDefs
import all TriangleRegions.Boundary
import all TriangleRegions.Chart
import all TriangleRegions.ChartDefs
import all TriangleRegions.Closure
import all TriangleRegions.CompactRatio
import all TriangleRegions.Context
import all TriangleRegions.Continuity
import all TriangleRegions.CornerShift
import all TriangleRegions.CycleFacts
import all TriangleRegions.DataFrontier
import all TriangleRegions.Defs
import all TriangleRegions.Envelope
import all TriangleRegions.Example
import all TriangleRegions.FaceDefs
import all TriangleRegions.Faces
import all TriangleRegions.Geometry
import all TriangleRegions.HighCut
import all TriangleRegions.Identified
import all TriangleRegions.ImageClosure
import all TriangleRegions.ImageInterior
import all TriangleRegions.Inverse
import all TriangleRegions.LargeSection
import all TriangleRegions.LocalSection
import all TriangleRegions.LowCut
import all TriangleRegions.Orientations
import all TriangleRegions.Outside
import all TriangleRegions.Panel
import all TriangleRegions.PanelDefs
import all TriangleRegions.Perturb
import all TriangleRegions.ProfileBoundary
import all TriangleRegions.ProfileDefs
import all TriangleRegions.ProfileLimit
import all TriangleRegions.RatioFrontier
import all TriangleRegions.RatioOpen
import all TriangleRegions.Rectangle
import all TriangleRegions.Robust
import all TriangleRegions.Sample
import all TriangleRegions.SampleDefs
import all TriangleRegions.Scales
import all TriangleRegions.Singleton
import all TriangleRegions.SingletonSlices
import all TriangleRegions.Slice
import all TriangleRegions.SmallBoundary
import all TriangleRegions.SmallDefs
import all TriangleRegions.StemFrontier
import all TriangleRegions.Surface
import all TriangleRegions.SurfaceDefs
import all TriangleRegions.Threshold
import all TriangleRegions.TwoSingles
import all TriangleRegions.Weights
import all TriangleRegions.Witness
import all TriangleRegions.Solution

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
  [("lem:symmetry", ``TriangleRegions.Cycle.mirror_valid),
   ("lem:symmetry", ``TriangleRegions.Params.mirror_value),
   ("lem:symmetry", ``TriangleRegions.Params.valid.ratios),
   ("lem:symmetry", ``TriangleRegions.Cycle.product_gap),
   ("thm:chart", ``TriangleRegions.Params.valid.chart),
   ("thm:chart", ``TriangleRegions.Values.feasible.inverse),
   ("thm:chart", ``TriangleRegions.Values.chart),
   ("thm:chart", ``TriangleRegions.Ratio.chart),
   ("thm:samples", ``TriangleRegions.Test.size),
   ("thm:samples", ``TriangleRegions.Test.finite_image),
   ("prop:tests", ``TriangleRegions.Cycle.ratio_gap),
   ("prop:tests", ``TriangleRegions.Cycle.orientation),
   ("prop:tests", ``TriangleRegions.limited_competition),
   ("prop:tests", ``TriangleRegions.published_tests),
   ("lem:perturb", ``TriangleRegions.Ratio.feasible.perturb),
   ("lem:perturb", ``TriangleRegions.Values.feasible.perturb),
   ("lem:perturb", ``TriangleRegions.Values.feasible.allowed_rise),
   ("lem:open", ``TriangleRegions.Ratio.strict_image),
   ("lem:open", ``TriangleRegions.Ratio.open_image),
   ("thm:ratio", ``TriangleRegions.Ratio.ends_iff),
   ("thm:ratio", ``TriangleRegions.Ratio.frontier_iff),
   ("lem:limit", ``TriangleRegions.Values.limit_iff),
   ("lem:limit", ``TriangleRegions.Values.zero_limit),
   ("thm:image", ``TriangleRegions.Values.interior_iff),
   ("thm:image", ``TriangleRegions.Values.frontier_iff),
   ("thm:envelope", ``TriangleRegions.Values.envelope),
   ("thm:envelope", ``TriangleRegions.Values.fold_certificate),
   ("prop:singlecut", ``TriangleRegions.Values.fold_excluded),
   ("prop:singlecut", ``TriangleRegions.fold_witness),
   ("prop:singlecut", ``TriangleRegions.isolated_witness),
   ("lem:pullback", ``TriangleRegions.Params.valid.pullback),
   ("thm:frontier", ``TriangleRegions.parameter_frontier),
   ("thm:frontier", ``TriangleRegions.parameter_collision),
   ("prop:witness", ``TriangleRegions.sharp_frontier),
   ("cor:regions", ``TriangleRegions.parameter_components),
   ("thm:surface", ``TriangleRegions.Barrier.image),
   ("thm:surface", ``TriangleRegions.Barrier.boundary_locus),
   ("thm:surface", ``TriangleRegions.Barrier.proper),
   ("lem:panel", ``TriangleRegions.Profile.panel_match),
   ("lem:profiles", ``TriangleRegions.Profile.limit_iff),
   ("lem:robust", ``TriangleRegions.Profile.robust),
   ("thm:profiles", ``TriangleRegions.Profile.frontier),
   ("thm:profiles", ``TriangleRegions.Profile.static_frontier),
   ("thm:single", ``TriangleRegions.Small.Input.valid.raw),
   ("thm:single", ``TriangleRegions.Small.Point.inS_iff),
   ("thm:single", ``TriangleRegions.Small.Point.cut_iff),
   ("thm:large", ``TriangleRegions.Small.Point.inA_iff),
   ("thm:threshold", ``TriangleRegions.Small.cut_bound),
   ("thm:threshold", ``TriangleRegions.Small.fibre_nonempty),
   ("thm:threshold", ``TriangleRegions.Small.bound_sup),
   ("thm:threshold", ``TriangleRegions.Small.bound_attained),
   ("thm:identify", ``TriangleRegions.Small.Point.identifiedS_iff),
   ("thm:identify", ``TriangleRegions.Small.Point.identifiedA_iff),
   ("thm:short", ``TriangleRegions.Small.Input.S_boundary),
   ("thm:short", ``TriangleRegions.Small.Input.A_boundary),
   ("thm:short", ``TriangleRegions.Small.Point.S_boundary),
   ("thm:short", ``TriangleRegions.Small.Point.A_boundary),
   ("thm:short", ``TriangleRegions.Small.Point.S_example),
   ("thm:short", ``TriangleRegions.Small.Point.A_example),
   ("cor:slices", ``TriangleRegions.Small.singleton_range),
   ("cor:slices", ``TriangleRegions.Small.diagonal_strict),
   ("cor:slices", ``TriangleRegions.Small.diagonal_root),
   ("cor:slices", ``TriangleRegions.Small.Point.past_diagonal),
   ("cor:slices", ``TriangleRegions.Small.Point.mirror_arc),
   ("thm:pair", ``TriangleRegions.Small.K_range),
   ("thm:pair", ``TriangleRegions.Small.large_iff),
   ("thm:pair", ``TriangleRegions.Small.small_iff),
   ("thm:pair", ``TriangleRegions.Small.large_identified),
   ("thm:pair", ``TriangleRegions.Small.large_boundary),
   ("thm:pair", ``TriangleRegions.Small.large_parameter),
   ("cor:contraction", ``TriangleRegions.Values.product_excluded),
   ("cor:contraction", ``TriangleRegions.Small.Point.product_images),
   ("cor:contraction", ``TriangleRegions.Small.contraction_pair),
   ("lem:sections", ``TriangleRegions.Small.Input.valid.sectionS),
   ("lem:sections", ``TriangleRegions.Small.Input.valid.sectionA),
   ("thm:context", ``TriangleRegions.rival_frontier),
   ("thm:context", ``TriangleRegions.Profile.unbounded_frontier),
   ("thm:context", ``TriangleRegions.Small.aboveS_frontier),
   ("thm:context", ``TriangleRegions.Small.aboveA_frontier),
   ("thm:context", ``TriangleRegions.Small.stem_frontier)]

elab "#verify_triangleregions" : command => do
  let env ← getEnv
  let included : List Name := [`TriangleRegions, `TriangleRegions.Attainment, `TriangleRegions.BoundDefs, `TriangleRegions.Boundary, `TriangleRegions.Chart, `TriangleRegions.ChartDefs, `TriangleRegions.Closure, `TriangleRegions.CompactRatio, `TriangleRegions.Context, `TriangleRegions.Continuity, `TriangleRegions.CornerShift, `TriangleRegions.CycleFacts, `TriangleRegions.DataFrontier, `TriangleRegions.Defs, `TriangleRegions.Envelope, `TriangleRegions.Example, `TriangleRegions.FaceDefs, `TriangleRegions.Faces, `TriangleRegions.Geometry, `TriangleRegions.HighCut, `TriangleRegions.Identified, `TriangleRegions.ImageClosure, `TriangleRegions.ImageInterior, `TriangleRegions.Inverse, `TriangleRegions.LargeSection, `TriangleRegions.LocalSection, `TriangleRegions.LowCut, `TriangleRegions.Orientations, `TriangleRegions.Outside, `TriangleRegions.Panel, `TriangleRegions.PanelDefs, `TriangleRegions.Perturb, `TriangleRegions.ProfileBoundary, `TriangleRegions.ProfileDefs, `TriangleRegions.ProfileLimit, `TriangleRegions.RatioFrontier, `TriangleRegions.RatioOpen, `TriangleRegions.Rectangle, `TriangleRegions.Robust, `TriangleRegions.Sample, `TriangleRegions.SampleDefs, `TriangleRegions.Scales, `TriangleRegions.Singleton, `TriangleRegions.SingletonSlices, `TriangleRegions.Slice, `TriangleRegions.SmallBoundary, `TriangleRegions.SmallDefs, `TriangleRegions.StemFrontier, `TriangleRegions.Surface, `TriangleRegions.SurfaceDefs, `TriangleRegions.Threshold, `TriangleRegions.TwoSingles, `TriangleRegions.Weights, `TriangleRegions.Witness, `TriangleRegions.Solution]
  let required : List Name := [`TriangleRegionsChallenge.mirror_cycle, `TriangleRegionsChallenge.mirror_data, `TriangleRegionsChallenge.cancel_stems, `TriangleRegionsChallenge.product_gap, `TriangleRegionsChallenge.odds_recover, `TriangleRegionsChallenge.odds_inverse, `TriangleRegionsChallenge.exact_image, `TriangleRegionsChallenge.ratio_image, `TriangleRegionsChallenge.root_bound, `TriangleRegionsChallenge.finite_image, `TriangleRegionsChallenge.ratio_gap, `TriangleRegionsChallenge.orientation, `TriangleRegionsChallenge.limited_competition, `TriangleRegionsChallenge.published_tests, `TriangleRegionsChallenge.ratio_perturb, `TriangleRegionsChallenge.fibre_perturb, `TriangleRegionsChallenge.competitor_perturb, `TriangleRegionsChallenge.strict_ratios, `TriangleRegionsChallenge.open_ratios, `TriangleRegionsChallenge.ratio_closure, `TriangleRegionsChallenge.ratio_boundary, `TriangleRegionsChallenge.observation_closure, `TriangleRegionsChallenge.product_closure, `TriangleRegionsChallenge.strict_interior, `TriangleRegionsChallenge.exact_image_boundary, `TriangleRegionsChallenge.observation_boundary, `TriangleRegionsChallenge.fold_certificate, `TriangleRegionsChallenge.fold_excluded, `TriangleRegionsChallenge.fold_witness, `TriangleRegionsChallenge.isolated_witness, `TriangleRegionsChallenge.frequency_transfer, `TriangleRegionsChallenge.parameter_frontier, `TriangleRegionsChallenge.parameter_collision, `TriangleRegionsChallenge.sharp_frontier, `TriangleRegionsChallenge.constant_regions, `TriangleRegionsChallenge.image_surface, `TriangleRegionsChallenge.parameter_surface, `TriangleRegionsChallenge.proper_surface, `TriangleRegionsChallenge.panel_match, `TriangleRegionsChallenge.profile_closure, `TriangleRegionsChallenge.robust_exclusion, `TriangleRegionsChallenge.profile_boundary, `TriangleRegionsChallenge.fixed_boundary, `TriangleRegionsChallenge.singleton_scales, `TriangleRegionsChallenge.singleton_image, `TriangleRegionsChallenge.gain_reduction, `TriangleRegionsChallenge.large_image, `TriangleRegionsChallenge.threshold, `TriangleRegionsChallenge.fibre_nonempty, `TriangleRegionsChallenge.bound_sup, `TriangleRegionsChallenge.bound_attained, `TriangleRegionsChallenge.identify_singleton, `TriangleRegionsChallenge.identify_large, `TriangleRegionsChallenge.singleton_stems, `TriangleRegionsChallenge.large_stems, `TriangleRegionsChallenge.singleton_frontier, `TriangleRegionsChallenge.large_frontier, `TriangleRegionsChallenge.singleton_example, `TriangleRegionsChallenge.large_example, `TriangleRegionsChallenge.singleton_range, `TriangleRegionsChallenge.increasing_diagonal, `TriangleRegionsChallenge.diagonal_root, `TriangleRegionsChallenge.beyond_diagonal, `TriangleRegionsChallenge.mirror_arc, `TriangleRegionsChallenge.gain_range, `TriangleRegionsChallenge.large_interval, `TriangleRegionsChallenge.small_interval, `TriangleRegionsChallenge.pair_identified, `TriangleRegionsChallenge.pair_frontier, `TriangleRegionsChallenge.pair_stem, `TriangleRegionsChallenge.product_excluded, `TriangleRegionsChallenge.product_images, `TriangleRegionsChallenge.contraction_pair, `TriangleRegionsChallenge.singleton_section, `TriangleRegionsChallenge.large_section, `TriangleRegionsChallenge.rival_frontier, `TriangleRegionsChallenge.unbounded_frontier, `TriangleRegionsChallenge.singleton_context, `TriangleRegionsChallenge.large_context, `TriangleRegionsChallenge.stem_context]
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

#verify_triangleregions
