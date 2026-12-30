module
public meta import Lean.Elab.Command
import all QuartetKmer
import all QuartetKmer.AllKDerivatives
import all QuartetKmer.AllKExpansion
import all QuartetKmer.AllKGeometry
import all QuartetKmer.AllKMain
import all QuartetKmer.Boundary
import all QuartetKmer.Certificates
import all QuartetKmer.Defs
import all QuartetKmer.Derivatives
import all QuartetKmer.Dimension
import all QuartetKmer.LocalOverlap
import all QuartetKmer.Main
import all QuartetKmer.Results
import all QuartetKmer.SmallFidelity
import all QuartetKmer.Solution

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
  [("lem:distance", ``QuartetKmer.source_formula),
   ("lem:distance", ``QuartetKmer.expected_distance_eq_iff),
   ("lem:distance", ``QuartetKmer.mer_normalized_distance_eq_iff),
   ("lem:source", ``QuartetKmer.source_realization),
   ("lem:paths", ``QuartetKmer.path_products_positive),
   ("lem:paths", ``QuartetKmer.opposite_path_products),
   ("prop:known", ``QuartetKmer.merSignal_strictMono),
   ("prop:known", ``QuartetKmer.fixed_population_distinct),
   ("prop:known", ``QuartetKmer.one_mer_distinct),
   ("lem:inverse", ``QuartetKmer.overlap_two_constraints),
   ("lem:inverse", ``QuartetKmer.exists_open_overlap_of_inward_direction),
   ("lem:parameters", ``QuartetKmer.exists_open_source_ambiguity),
   ("lem:tangent", ``QuartetKmer.slopeX_pos),
   ("lem:tangent", ``QuartetKmer.population_tangent),
   ("lem:tangent", ``QuartetKmer.population_tangent_pos),
   ("lem:tangent", ``QuartetKmer.population_ratio_derivative),
   ("lem:scales", ``QuartetKmer.small_fidelity_ordering),
   ("lem:scales", ``QuartetKmer.exists_positive_population_quotients),
   ("lem:derivatives", ``QuartetKmer.mer_star_same_image),
   ("lem:derivatives", ``QuartetKmer.merChart12_hasStrictFDerivAt),
   ("lem:derivatives", ``QuartetKmer.merChart14_hasStrictFDerivAt),
   ("lem:derivatives", ``QuartetKmer.unit_jacobians),
   ("lem:quotient", ``QuartetKmer.quotient12),
   ("lem:quotient", ``QuartetKmer.quotient14),
   ("lem:quotient", ``QuartetKmer.quotient_injectivity),
   ("lem:quotient", ``QuartetKmer.quotient_inward_coordinate),
   ("lem:inward", ``QuartetKmer.merJacobian12_injective),
   ("lem:inward", ``QuartetKmer.merJacobian14_injective),
   ("lem:inward", ``QuartetKmer.opposite_population_velocities),
   ("thm:band", ``QuartetKmer.band_overlap),
   ("cor:signals", ``QuartetKmer.all_k_open_overlap),
   ("cor:signals", ``QuartetKmer.all_k_open_parameter_ambiguity),
   ("cor:signals", ``QuartetKmer.band_parameter_ambiguity),
   ("thm:distance", ``QuartetKmer.all_k_distance_open_overlap),
   ("thm:distance", ``QuartetKmer.all_k_distance_collision),
   ("thm:distance", ``QuartetKmer.band_expected_distance_overlap),
   ("thm:distance", ``QuartetKmer.overlap_iff),
   ("thm:dimension", ``QuartetKmer.source_open_overlap),
   ("thm:dimension", ``QuartetKmer.dimension_of_open_subset),
   ("thm:dimension", ``QuartetKmer.definition_4_1_fails),
   ("lem:certificate", ``QuartetKmer.two_mer_charts),
   ("lem:certificate", ``QuartetKmer.star_same_image),
   ("lem:certificate", ``QuartetKmer.rational_derivatives),
   ("lem:certificate", ``QuartetKmer.nonsingular_certificate),
   ("lem:certificate", ``QuartetKmer.inward_certificate),
   ("prop:example", ``QuartetKmer.two_mer_open_overlap),
   ("prop:example", ``QuartetKmer.two_mer_open_parameter_ambiguity),
   ("prop:example", ``QuartetKmer.normalized_distance_eq_iff),
   ("prop:example", ``QuartetKmer.two_mer_distance_collision)]

elab "#verify_quartetkmer" : command => do
  let env ← getEnv
  let included : List Name := [`QuartetKmer,
    `QuartetKmer.AllKDerivatives,
    `QuartetKmer.AllKExpansion,
    `QuartetKmer.AllKGeometry,
    `QuartetKmer.AllKMain,
    `QuartetKmer.Boundary,
    `QuartetKmer.Certificates,
    `QuartetKmer.Defs,
    `QuartetKmer.Derivatives,
    `QuartetKmer.Dimension,
    `QuartetKmer.LocalOverlap,
    `QuartetKmer.Main,
    `QuartetKmer.Results,
    `QuartetKmer.SmallFidelity,
    `QuartetKmer.Solution]
  let required : List Name := [`QuartetKmerChallenge.source_formula,
    `QuartetKmerChallenge.expected_distance_eq_iff,
    `QuartetKmerChallenge.mer_normalized_distance_eq_iff,
    `QuartetKmerChallenge.source_realization,
    `QuartetKmerChallenge.path_products_positive,
    `QuartetKmerChallenge.opposite_path_products,
    `QuartetKmerChallenge.merSignal_strictMono,
    `QuartetKmerChallenge.fixed_population_distinct,
    `QuartetKmerChallenge.one_mer_distinct,
    `QuartetKmerChallenge.overlap_two_constraints,
    `QuartetKmerChallenge.exists_open_overlap_of_inward_direction,
    `QuartetKmerChallenge.exists_open_source_ambiguity,
    `QuartetKmerChallenge.slopeX_pos,
    `QuartetKmerChallenge.population_tangent,
    `QuartetKmerChallenge.population_tangent_pos,
    `QuartetKmerChallenge.population_ratio_derivative,
    `QuartetKmerChallenge.small_fidelity_ordering,
    `QuartetKmerChallenge.exists_positive_population_quotients,
    `QuartetKmerChallenge.mer_star_same_image,
    `QuartetKmerChallenge.merChart12_hasStrictFDerivAt,
    `QuartetKmerChallenge.merChart14_hasStrictFDerivAt,
    `QuartetKmerChallenge.unit_jacobians,
    `QuartetKmerChallenge.quotient12,
    `QuartetKmerChallenge.quotient14,
    `QuartetKmerChallenge.quotient_injectivity,
    `QuartetKmerChallenge.quotient_inward_coordinate,
    `QuartetKmerChallenge.merJacobian12_injective,
    `QuartetKmerChallenge.merJacobian14_injective,
    `QuartetKmerChallenge.opposite_population_velocities,
    `QuartetKmerChallenge.band_overlap,
    `QuartetKmerChallenge.all_k_open_overlap,
    `QuartetKmerChallenge.all_k_open_parameter_ambiguity,
    `QuartetKmerChallenge.band_parameter_ambiguity,
    `QuartetKmerChallenge.all_k_distance_open_overlap,
    `QuartetKmerChallenge.all_k_distance_collision,
    `QuartetKmerChallenge.band_expected_distance_overlap,
    `QuartetKmerChallenge.overlap_iff,
    `QuartetKmerChallenge.source_open_overlap,
    `QuartetKmerChallenge.dimension_of_open_subset,
    `QuartetKmerChallenge.definition_4_1_fails,
    `QuartetKmerChallenge.two_mer_charts,
    `QuartetKmerChallenge.star_same_image,
    `QuartetKmerChallenge.rational_derivatives,
    `QuartetKmerChallenge.nonsingular_certificate,
    `QuartetKmerChallenge.inward_certificate,
    `QuartetKmerChallenge.two_mer_open_overlap,
    `QuartetKmerChallenge.two_mer_open_parameter_ambiguity,
    `QuartetKmerChallenge.normalized_distance_eq_iff,
    `QuartetKmerChallenge.two_mer_distance_collision]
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

#verify_quartetkmer
