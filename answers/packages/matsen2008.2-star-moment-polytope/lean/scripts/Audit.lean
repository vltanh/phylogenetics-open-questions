module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all StarMoments.Adjacency
import all StarMoments.AllSites
import all StarMoments.Automatic
import all StarMoments.BalanceJump
import all StarMoments.CFN
import all StarMoments.CFNDefs
import all StarMoments.CentralGrowth
import all StarMoments.Clash
import all StarMoments.Defs
import all StarMoments.FaceDefs
import all StarMoments.Faces
import all StarMoments.FacetGrowth
import all StarMoments.FullStar
import all StarMoments.Inversion
import all StarMoments.Irredundant
import all StarMoments.Join
import all StarMoments.LayerDefs
import all StarMoments.LayerFamily
import all StarMoments.LiftRows
import all StarMoments.LowerBound
import all StarMoments.Marginals
import all StarMoments.MarkedRows
import all StarMoments.MarkedSupport
import all StarMoments.Midpoints
import all StarMoments.MinimalRows
import all StarMoments.Obstructions
import all StarMoments.Oscillation
import all StarMoments.OutsideTables
import all StarMoments.Packing
import all StarMoments.PatternDefs
import all StarMoments.Polygon
import all StarMoments.Polytope
import all StarMoments.PositiveDefs
import all StarMoments.PositiveTables
import all StarMoments.Radial
import all StarMoments.RadialDefs
import all StarMoments.Scalar
import all StarMoments.Shells
import all StarMoments.SiteMinimum
import all StarMoments.Sites
import all StarMoments.StarDefs
import all StarMoments.StepRows
import all StarMoments.ThroughRows
import all StarMoments.Triples
import all StarMoments.Walsh
import all StarMoments.WitnessDefs
import all StarMoments.Solution

/-!
# Axiom and dependency audit

Each library module and the Solution are imported with proof bodies visible.
The audit follows the constants used by every declaration, checks the standard
axiom list and records target dependencies in `.lake/route_deps.tsv`.
-/

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("character_orthogonal", ``StarMoments.character_orthogonal),
   ("reconstruct", ``StarMoments.reconstruct),
   ("fourier_marginal", ``StarMoments.fourier_marginal),
   ("site_transform", ``StarMoments.site_transform),
   ("bernoulli_table", ``StarMoments.bernoulli_table),
   ("closed_law", ``StarMoments.closed_law),
   ("closed_iff_star", ``StarMoments.closed_iff_star),
   ("inverse_upper", ``StarMoments.inverse_upper),
   ("upper_inverse", ``StarMoments.upper_inverse),
   ("star_completion", ``StarMoments.star_completion),
   ("feasible_shift", ``StarMoments.feasible_shift),
   ("rows_spec", ``StarMoments.rows_spec),
   ("surviving_pair", ``StarMoments.surviving_pair),
   ("next_rows", ``StarMoments.next_rows),
   ("balanced_odd", ``StarMoments.balanced_odd),
   ("full_rows_iff", ``StarMoments.full_rows_iff),
   ("full_iff_halfspaces", ``StarMoments.full_iff_halfspaces),
   ("score_endpoints", ``StarMoments.score_endpoints),
   ("closed_iff_halfspaces", ``StarMoments.closed_iff_halfspaces),
   ("facet_iff", ``StarMoments.facet_iff),
   ("normal_facet", ``StarMoments.normal_facet),
   ("facet_form", ``StarMoments.facet_form),
   ("outside_normalized", ``StarMoments.outside_normalized),
   ("outside_not_star", ``StarMoments.outside_not_star),
   ("average_star", ``StarMoments.average_star),
   ("rejection_count", ``StarMoments.rejection_count),
   ("halfspace_count", ``StarMoments.halfspace_count),
   ("rows_lower_bound", ``StarMoments.rows_lower_bound),
   ("rows_upper_bound", ``StarMoments.rows_upper_bound),
   ("irredundant", ``StarMoments.irredundant),
   ("bad_pattern", ``StarMoments.bad_pattern),
   ("positive_count", ``StarMoments.positive_count),
   ("packing_exponent_le", ``StarMoments.packing_exponent_le),
   ("packing_exponent", ``StarMoments.packing_exponent),
   ("rejection_floor", ``StarMoments.rejection_floor),
   ("halfspace_floor", ``StarMoments.halfspace_floor),
   ("rows_floor", ``StarMoments.rows_floor),
   ("positive_floor", ``StarMoments.positive_floor),
   ("monochromatic_weight", ``StarMoments.monochromatic_weight),
   ("site_support", ``StarMoments.site_support),
   ("site_row_unique", ``StarMoments.site_row_unique),
   ("site_row_mem", ``StarMoments.site_row_mem),
   ("automatic_rows_iff", ``StarMoments.automatic_rows_iff),
   ("automatic_site_score", ``StarMoments.automatic_site_score),
   ("automatic_rows_card", ``StarMoments.automatic_rows_card),
   ("positive_rows_card", ``StarMoments.positive_rows_card),
   ("positive_site_count", ``StarMoments.positive_site_count),
   ("full_profile_count", ``StarMoments.full_profile_count),
   ("through_origin_count", ``StarMoments.through_origin_count),
   ("through_profile_count", ``StarMoments.through_profile_count),
   ("positive_site_iff", ``StarMoments.positive_site_iff),
   ("normalized_site_minimum", ``StarMoments.normalized_site_minimum),
   ("tight_count", ``StarMoments.tight_count),
   ("all_site_count", ``StarMoments.all_site_count),
   ("all_site_minimum", ``StarMoments.all_site_minimum),
   ("common_profiles", ``StarMoments.common_profiles),
   ("midpoint_profiles", ``StarMoments.midpoint_profiles),
   ("midpoint_positive", ``StarMoments.midpoint_positive),
   ("force_step", ``StarMoments.force_step),
   ("terminal_layer", ``StarMoments.terminal_layer),
   ("attach_layer", ``StarMoments.attach_layer),
   ("lift_layer", ``StarMoments.lift_layer),
   ("descend_support", ``StarMoments.descend_support),
   ("row_family", ``StarMoments.row_family),
   ("row_at", ``StarMoments.row_at),
   ("subset_row_count", ``StarMoments.subset_row_count),
   ("central_bound", ``StarMoments.central_bound),
   ("double_exponential_rows", ``StarMoments.double_exponential_rows),
   ("double_exponential_profile_count", ``StarMoments.double_exponential_profile_count),
   ("double_exponential_positive_count", ``StarMoments.double_exponential_positive_count),
   ("oscillating_scalar", ``StarMoments.oscillating_scalar),
   ("radial_parity", ``StarMoments.radial_parity),
   ("shell_balance_core", ``StarMoments.shell_balance_core),
   ("forced_shells", ``StarMoments.forced_shells),
   ("marked_layer", ``StarMoments.marked_layer),
   ("marked_family", ``StarMoments.marked_family),
   ("marked_row_count", ``StarMoments.marked_row_count),
   ("central_marked", ``StarMoments.central_marked),
   ("central_marked_estimate", ``StarMoments.central_marked_estimate),
   ("central_profile_count", ``StarMoments.central_profile_count),
   ("central_symmetric_count", ``StarMoments.central_symmetric_count),
   ("projection_iff_halfspaces", ``StarMoments.projection_iff_halfspaces),
   ("halfspaces_certificate", ``StarMoments.halfspaces_certificate),
   ("certificate_projection", ``StarMoments.certificate_projection),
   ("full_projection_iff_halfspaces", ``StarMoments.full_projection_iff_halfspaces),
   ("normalized_four", ``StarMoments.normalized_four),
   ("normalized_five", ``StarMoments.normalized_five),
   ("robust_nonmembership", ``StarMoments.robust_nonmembership),
   ("flat_star_of_threshold", ``StarMoments.flat_star_of_threshold),
   ("full_flat_iff", ``StarMoments.full_flat_iff),
   ("degree_two_fourier", ``StarMoments.degree_two_fourier),
   ("degree_two_density_formula", ``StarMoments.degree_two_density_formula),
   ("five_mass_probability", ``StarMoments.five_mass_probability),
   ("five_moments_exact", ``StarMoments.five_moments_exact),
   ("quintet_mass", ``StarMoments.quintet_mass),
   ("quintet_four_marginal_star", ``StarMoments.quintet_four_marginal_star),
   ("quintet_full_not_star", ``StarMoments.quintet_full_not_star),
   ("every_proper_marginal_obstruction", ``StarMoments.every_proper_marginal_obstruction),
   ("closed_obstruction", ``StarMoments.closed_obstruction)]

meta def solutionResults : List Name :=
  [``StarMomentsChallenge.character_orthogonal,
   ``StarMomentsChallenge.reconstruct,
   ``StarMomentsChallenge.fourier_marginal,
   ``StarMomentsChallenge.site_transform,
   ``StarMomentsChallenge.bernoulli_table,
   ``StarMomentsChallenge.closed_law,
   ``StarMomentsChallenge.closed_iff_star,
   ``StarMomentsChallenge.inverse_upper,
   ``StarMomentsChallenge.upper_inverse,
   ``StarMomentsChallenge.star_completion,
   ``StarMomentsChallenge.feasible_shift,
   ``StarMomentsChallenge.rows_spec,
   ``StarMomentsChallenge.surviving_pair,
   ``StarMomentsChallenge.next_rows,
   ``StarMomentsChallenge.balanced_odd,
   ``StarMomentsChallenge.full_rows_iff,
   ``StarMomentsChallenge.full_iff_halfspaces,
   ``StarMomentsChallenge.score_endpoints,
   ``StarMomentsChallenge.closed_iff_halfspaces,
   ``StarMomentsChallenge.facet_iff,
   ``StarMomentsChallenge.normal_facet,
   ``StarMomentsChallenge.facet_form,
   ``StarMomentsChallenge.outside_normalized,
   ``StarMomentsChallenge.outside_not_star,
   ``StarMomentsChallenge.average_star,
   ``StarMomentsChallenge.rejection_count,
   ``StarMomentsChallenge.halfspace_count,
   ``StarMomentsChallenge.rows_lower_bound,
   ``StarMomentsChallenge.rows_upper_bound,
   ``StarMomentsChallenge.irredundant,
   ``StarMomentsChallenge.bad_pattern,
   ``StarMomentsChallenge.positive_count,
   ``StarMomentsChallenge.packing_exponent_le,
   ``StarMomentsChallenge.packing_exponent,
   ``StarMomentsChallenge.rejection_floor,
   ``StarMomentsChallenge.halfspace_floor,
   ``StarMomentsChallenge.rows_floor,
   ``StarMomentsChallenge.positive_floor,
   ``StarMomentsChallenge.monochromatic_weight,
   ``StarMomentsChallenge.site_support,
   ``StarMomentsChallenge.site_row_unique,
   ``StarMomentsChallenge.site_row_mem,
   ``StarMomentsChallenge.automatic_rows_iff,
   ``StarMomentsChallenge.automatic_site_score,
   ``StarMomentsChallenge.automatic_rows_card,
   ``StarMomentsChallenge.positive_rows_card,
   ``StarMomentsChallenge.positive_site_count,
   ``StarMomentsChallenge.full_profile_count,
   ``StarMomentsChallenge.through_origin_count,
   ``StarMomentsChallenge.through_profile_count,
   ``StarMomentsChallenge.positive_site_iff,
   ``StarMomentsChallenge.normalized_site_minimum,
   ``StarMomentsChallenge.tight_count,
   ``StarMomentsChallenge.all_site_count,
   ``StarMomentsChallenge.all_site_minimum,
   ``StarMomentsChallenge.common_profiles,
   ``StarMomentsChallenge.midpoint_profiles,
   ``StarMomentsChallenge.midpoint_positive,
   ``StarMomentsChallenge.force_step,
   ``StarMomentsChallenge.terminal_layer,
   ``StarMomentsChallenge.attach_layer,
   ``StarMomentsChallenge.lift_layer,
   ``StarMomentsChallenge.descend_support,
   ``StarMomentsChallenge.row_family,
   ``StarMomentsChallenge.row_at,
   ``StarMomentsChallenge.subset_row_count,
   ``StarMomentsChallenge.central_bound,
   ``StarMomentsChallenge.double_exponential_rows,
   ``StarMomentsChallenge.double_exponential_profile_count,
   ``StarMomentsChallenge.double_exponential_positive_count,
   ``StarMomentsChallenge.oscillating_scalar,
   ``StarMomentsChallenge.radial_parity,
   ``StarMomentsChallenge.shell_balance_core,
   ``StarMomentsChallenge.forced_shells,
   ``StarMomentsChallenge.marked_layer,
   ``StarMomentsChallenge.marked_family,
   ``StarMomentsChallenge.marked_row_count,
   ``StarMomentsChallenge.central_marked,
   ``StarMomentsChallenge.central_marked_estimate,
   ``StarMomentsChallenge.central_profile_count,
   ``StarMomentsChallenge.central_symmetric_count,
   ``StarMomentsChallenge.projection_iff_halfspaces,
   ``StarMomentsChallenge.halfspaces_certificate,
   ``StarMomentsChallenge.certificate_projection,
   ``StarMomentsChallenge.full_projection_iff_halfspaces,
   ``StarMomentsChallenge.normalized_four,
   ``StarMomentsChallenge.normalized_five,
   ``StarMomentsChallenge.robust_nonmembership,
   ``StarMomentsChallenge.flat_star_of_threshold,
   ``StarMomentsChallenge.full_flat_iff,
   ``StarMomentsChallenge.degree_two_fourier,
   ``StarMomentsChallenge.degree_two_density_formula,
   ``StarMomentsChallenge.five_mass_probability,
   ``StarMomentsChallenge.five_moments_exact,
   ``StarMomentsChallenge.quintet_mass,
   ``StarMomentsChallenge.quintet_four_marginal_star,
   ``StarMomentsChallenge.quintet_full_not_star,
   ``StarMomentsChallenge.every_proper_marginal_obstruction,
   ``StarMomentsChallenge.closed_obstruction]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`StarMoments).isPrefixOf m && m != `StarMoments.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results the proof of `root` reaches from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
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

/-- A code span without spaces or commas in the docstring of `c` can be its TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "none" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- Each route lists the docstring labels and dependencies of a numbered result.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
