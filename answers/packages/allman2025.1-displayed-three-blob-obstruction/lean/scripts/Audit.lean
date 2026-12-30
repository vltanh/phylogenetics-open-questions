module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all ThreeBlob.Bounds
import all ThreeBlob.Channels
import all ThreeBlob.Covariance
import all ThreeBlob.Cuts
import all ThreeBlob.Defs
import all ThreeBlob.Exchange
import all ThreeBlob.Fork
import all ThreeBlob.Identification
import all ThreeBlob.Independence
import all ThreeBlob.Main
import all ThreeBlob.MetricDefs
import all ThreeBlob.NetworkDefs
import all ThreeBlob.Obstruction
import all ThreeBlob.Paths
import all ThreeBlob.Program
import all ThreeBlob.Regions
import all ThreeBlob.SampleDefs
import all ThreeBlob.Section
import all ThreeBlob.Support
import all ThreeBlob.TestDefs
import all ThreeBlob.TopologyDefs
import all ThreeBlob.Triangle
import all ThreeBlob.Tripod
import all ThreeBlob.Solution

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
  [("concrete_binary_network", ``ThreeBlob.concrete_binary_network),
   ("concrete_three_blob", ``ThreeBlob.concrete_three_blob),
   ("actual_switching_edges", ``ThreeBlob.actual_switching_edges),
   ("switching_reduction", ``ThreeBlob.switching_reduction),
   ("grafted_switching", ``ThreeBlob.grafted_switching),
   ("triangle_law_eq_atom", ``ThreeBlob.triangle_law_eq_atom),
   ("mixture_contraction", ``ThreeBlob.mixture_contraction),
   ("no_topological_detector", ``ThreeBlob.no_topological_detector),
   ("three_port_cut_enumeration", ``ThreeBlob.three_port_cut_enumeration),
   ("three_port_cut_absorption", ``ThreeBlob.three_port_cut_absorption),
   ("lifted_three_port_absorption", ``ThreeBlob.lifted_three_port_absorption),
   ("fork_exists", ``ThreeBlob.Network.fork_exists),
   ("closed_of_dominates", ``ThreeBlob.Network.closed_of_dominates),
   ("star_iff", ``ThreeBlob.Network.star_iff),
   ("move_of_not_star", ``ThreeBlob.Network.move_of_not_star),
   ("arm_disjoint", ``ThreeBlob.Network.arm_disjoint),
   ("locality", ``ThreeBlob.Network.locality),
   ("recombine", ``ThreeBlob.Network.recombine),
   ("no_movement", ``ThreeBlob.Network.no_movement),
   ("star_of_unique_parents", ``ThreeBlob.Network.star_of_unique_parents),
   ("triangle_moves", ``ThreeBlob.triangle_moves),
   ("distinct_status", ``ThreeBlob.distinct_status),
   ("core_edges", ``ThreeBlob.core_edges),
   ("core_collapse", ``ThreeBlob.core_collapse),
   ("all_quartets", ``ThreeBlob.all_quartets),
   ("no_cf_detector", ``ThreeBlob.no_cf_detector),
   ("tripod_arm_recovery", ``ThreeBlob.tripod_arm_recovery),
   ("distance_eq", ``ThreeBlob.Network.distance_eq),
   ("distance_recovery", ``ThreeBlob.Network.distance_recovery),
   ("two_state_covariance", ``ThreeBlob.two_state_covariance),
   ("metric_covariance_formula", ``ThreeBlob.metric_covariance_formula),
   ("metric_covariance_negative", ``ThreeBlob.metric_covariance_negative),
   ("metric_covariance_zero_iff", ``ThreeBlob.metric_covariance_zero_iff),
   ("decorated_covariance_formula", ``ThreeBlob.decorated_covariance_formula),
   ("independent_noise_covariance_zero", ``ThreeBlob.independent_noise_covariance_zero),
   ("decorated_independent_covariance", ``ThreeBlob.decorated_independent_covariance),
   ("decorated_covariance_negative_iff", ``ThreeBlob.decorated_covariance_negative_iff),
   ("observable", ``ThreeBlob.Network.observable),
   ("support_range", ``ThreeBlob.Network.support_range),
   ("triangle_rows", ``ThreeBlob.triangle_rows),
   ("triangle_lengths", ``ThreeBlob.triangle_lengths),
   ("triangle_signal", ``ThreeBlob.triangle_signal),
   ("triangle_pointwise", ``ThreeBlob.triangle_pointwise),
   ("rectangular_of_star", ``ThreeBlob.Network.rectangular_of_star),
   ("arms_relabel", ``ThreeBlob.Network.arms_relabel),
   ("detects", ``ThreeBlob.Network.detects),
   ("section_null", ``ThreeBlob.Network.section_null),
   ("move_length", ``ThreeBlob.Network.move_length),
   ("generic_projection", ``ThreeBlob.Network.generic_projection),
   ("generic_lengths", ``ThreeBlob.Network.generic_lengths),
   ("metric_identification", ``ThreeBlob.Network.metric_identification),
   ("switching_positive", ``ThreeBlob.Network.switching_positive),
   ("switching_normalized", ``ThreeBlob.Network.switching_normalized),
   ("dt_identification", ``ThreeBlob.Network.dt_identification),
   ("product_covariance", ``ThreeBlob.Network.product_covariance),
   ("star_covariance", ``ThreeBlob.Network.star_covariance),
   ("covariance_expand", ``ThreeBlob.Network.covariance_expand),
   ("finite_roots", ``ThreeBlob.Network.finite_roots),
   ("covariance_detects", ``ThreeBlob.Network.covariance_detects),
   ("covariance_identification", ``ThreeBlob.Network.covariance_identification),
   ("switching_covariance_polynomial", ``ThreeBlob.switching_covariance_polynomial),
   ("polynomial_exception_proper", ``ThreeBlob.polynomial_exception_proper),
   ("network_polynomial", ``ThreeBlob.Network.network_polynomial),
   ("nonzero_polynomial", ``ThreeBlob.Network.nonzero_polynomial),
   ("avoid_sum", ``ThreeBlob.Network.avoid_sum),
   ("coupon_bound", ``ThreeBlob.Network.coupon_bound),
   ("witness_bound", ``ThreeBlob.Network.witness_bound),
   ("support_consistent", ``ThreeBlob.Network.support_consistent),
   ("inference", ``ThreeBlob.Network.inference),
   ("simultaneous", ``ThreeBlob.Network.simultaneous),
   ("cartesian_iff", ``ThreeBlob.cartesian_iff),
   ("program_identifies", ``ThreeBlob.program_identifies)]

meta def solutionResults : List Name :=
  [``ThreeBlobChallenge.concrete_binary_network,
   ``ThreeBlobChallenge.concrete_three_blob,
   ``ThreeBlobChallenge.actual_switching_edges,
   ``ThreeBlobChallenge.switching_reduction,
   ``ThreeBlobChallenge.grafted_switching,
   ``ThreeBlobChallenge.triangle_law_eq_atom,
   ``ThreeBlobChallenge.mixture_contraction,
   ``ThreeBlobChallenge.no_topological_detector,
   ``ThreeBlobChallenge.three_port_cut_enumeration,
   ``ThreeBlobChallenge.three_port_cut_absorption,
   ``ThreeBlobChallenge.lifted_three_port_absorption,
   ``ThreeBlobChallenge.fork_exists,
   ``ThreeBlobChallenge.closed_of_dominates,
   ``ThreeBlobChallenge.star_iff,
   ``ThreeBlobChallenge.move_of_not_star,
   ``ThreeBlobChallenge.arm_disjoint,
   ``ThreeBlobChallenge.locality,
   ``ThreeBlobChallenge.recombine,
   ``ThreeBlobChallenge.no_movement,
   ``ThreeBlobChallenge.star_of_unique_parents,
   ``ThreeBlobChallenge.triangle_moves,
   ``ThreeBlobChallenge.distinct_status,
   ``ThreeBlobChallenge.core_edges,
   ``ThreeBlobChallenge.core_collapse,
   ``ThreeBlobChallenge.all_quartets,
   ``ThreeBlobChallenge.no_cf_detector,
   ``ThreeBlobChallenge.tripod_arm_recovery,
   ``ThreeBlobChallenge.distance_eq,
   ``ThreeBlobChallenge.distance_recovery,
   ``ThreeBlobChallenge.two_state_covariance,
   ``ThreeBlobChallenge.metric_covariance_formula,
   ``ThreeBlobChallenge.metric_covariance_negative,
   ``ThreeBlobChallenge.metric_covariance_zero_iff,
   ``ThreeBlobChallenge.decorated_covariance_formula,
   ``ThreeBlobChallenge.independent_noise_covariance_zero,
   ``ThreeBlobChallenge.decorated_independent_covariance,
   ``ThreeBlobChallenge.decorated_covariance_negative_iff,
   ``ThreeBlobChallenge.observable,
   ``ThreeBlobChallenge.support_range,
   ``ThreeBlobChallenge.triangle_rows,
   ``ThreeBlobChallenge.triangle_lengths,
   ``ThreeBlobChallenge.triangle_signal,
   ``ThreeBlobChallenge.triangle_pointwise,
   ``ThreeBlobChallenge.rectangular_of_star,
   ``ThreeBlobChallenge.arms_relabel,
   ``ThreeBlobChallenge.detects,
   ``ThreeBlobChallenge.section_null,
   ``ThreeBlobChallenge.move_length,
   ``ThreeBlobChallenge.generic_projection,
   ``ThreeBlobChallenge.generic_lengths,
   ``ThreeBlobChallenge.metric_identification,
   ``ThreeBlobChallenge.switching_positive,
   ``ThreeBlobChallenge.switching_normalized,
   ``ThreeBlobChallenge.dt_identification,
   ``ThreeBlobChallenge.product_covariance,
   ``ThreeBlobChallenge.star_covariance,
   ``ThreeBlobChallenge.covariance_expand,
   ``ThreeBlobChallenge.finite_roots,
   ``ThreeBlobChallenge.covariance_detects,
   ``ThreeBlobChallenge.covariance_identification,
   ``ThreeBlobChallenge.switching_covariance_polynomial,
   ``ThreeBlobChallenge.polynomial_exception_proper,
   ``ThreeBlobChallenge.network_polynomial,
   ``ThreeBlobChallenge.nonzero_polynomial,
   ``ThreeBlobChallenge.avoid_sum,
   ``ThreeBlobChallenge.coupon_bound,
   ``ThreeBlobChallenge.witness_bound,
   ``ThreeBlobChallenge.support_consistent,
   ``ThreeBlobChallenge.inference,
   ``ThreeBlobChallenge.simultaneous,
   ``ThreeBlobChallenge.cartesian_iff,
   ``ThreeBlobChallenge.program_identifies]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`ThreeBlob).isPrefixOf m && m != `ThreeBlob.Challenge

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
