module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all Discordance.Alias
import all Discordance.Attribution
import all Discordance.Bounds
import all Discordance.Causes
import all Discordance.Clock
import all Discordance.ClockComparison
import all Discordance.ClockDefs
import all Discordance.ClockPosterior
import all Discordance.Comparison
import all Discordance.Cube
import all Discordance.Defs
import all Discordance.Design
import all Discordance.DesignDefs
import all Discordance.Estimation
import all Discordance.Exceptions
import all Discordance.Exposure
import all Discordance.History
import all Discordance.HistoryDefs
import all Discordance.JointDefs
import all Discordance.Moments
import all Discordance.Origin
import all Discordance.PanelDefs
import all Discordance.Patterns
import all Discordance.Pencil
import all Discordance.Poles
import all Discordance.Posterior
import all Discordance.Ranges
import all Discordance.RateDefs
import all Discordance.Rates
import all Discordance.Recover
import all Discordance.Recovery
import all Discordance.Results
import all Discordance.Sharp
import all Discordance.Transport
import all Discordance.Triplet
import all Discordance.TripletDefs
import all Discordance.TripletPosterior
import all Discordance.Visible
import all Discordance.Solution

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
  [("clock_equation", ``Discordance.Proof.clock_equation),
   ("clock_law", ``Discordance.Proof.clock_law),
   ("resolvent_span", ``Discordance.Proof.resolvent_span),
   ("clock_cutoff", ``Discordance.Proof.clock_cutoff),
   ("clock_conditional", ``Discordance.Proof.clock_conditional),
   ("clock_posterior", ``Discordance.Proof.clock_posterior),
   ("triplet_frequency", ``Discordance.Proof.triplet_frequency),
   ("calibration_range", ``Discordance.Proof.calibration_range),
   ("triplet_recovery", ``Discordance.Proof.triplet_recovery),
   ("exchange_criterion", ``Discordance.Proof.exchange_criterion),
   ("triplet_alias", ``Discordance.Proof.triplet_alias),
   ("causes_split", ``Discordance.Proof.causes_split),
   ("causes_law", ``Discordance.Proof.causes_law),
   ("triplet_attribution", ``Discordance.Proof.triplet_attribution),
   ("coupling_mismatch_lower", ``Discordance.Proof.coupling_mismatch_lower),
   ("attain_mandatory_mismatch", ``Discordance.Proof.attain_mandatory_mismatch),
   ("sharp_bounded_exchange", ``Discordance.Proof.sharp_bounded_exchange),
   ("exchange_interval", ``Discordance.Proof.exchange_interval),
   ("binary_cost", ``Discordance.Proof.binary_cost),
   ("binary_concordance_interval", ``Discordance.Proof.binary_concordance_interval),
   ("sharp_joint", ``Discordance.Proof.sharp_joint),
   ("table_equivalence", ``Discordance.Proof.table_equivalence),
   ("table_fraction", ``Discordance.Proof.table_fraction),
   ("sharp_attribution", ``Discordance.Proof.sharp_attribution),
   ("fixed_attribution", ``Discordance.Proof.fixed_attribution),
   ("exposure_increment", ``Discordance.Proof.exposure_increment),
   ("three_exposure_decay", ``Discordance.Proof.three_exposure_decay),
   ("recover_hazard", ``Discordance.Proof.recover_hazard),
   ("two_exposure_alias", ``Discordance.Proof.two_exposure_alias),
   ("two_exposure_law", ``Discordance.Proof.two_exposure_law),
   ("positive_exposure_ratio_interval", ``Discordance.Proof.positive_exposure_ratio_interval),
   ("recover_response", ``Discordance.Proof.recover_response),
   ("recover_contrast", ``Discordance.Proof.recover_contrast),
   ("pattern_prob", ``Discordance.Proof.pattern_prob),
   ("expected_contrast", ``Discordance.Proof.expected_contrast),
   ("observation_sum", ``Discordance.Proof.observation_sum),
   ("mechanism_law", ``Discordance.Proof.mechanism_law),
   ("observation_law", ``Discordance.Proof.observation_law),
   ("attribution_law", ``Discordance.Proof.attribution_law),
   ("separate_weights", ``Discordance.Proof.separate_weights),
   ("spectral_match", ``Discordance.Proof.spectral_match),
   ("panel_match", ``Discordance.Proof.panel_match),
   ("panel_cutoff", ``Discordance.Proof.panel_cutoff),
   ("real_cutoff", ``Discordance.Proof.real_cutoff),
   ("sampling_lower_bound", ``Discordance.Proof.sampling_lower_bound),
   ("rate_locus", ``Discordance.Proof.rate_locus),
   ("matches_law", ``Discordance.Proof.matches_law),
   ("fits_iff", ``Discordance.Proof.fits_iff),
   ("history_interval", ``Discordance.Proof.history_interval),
   ("posterior_match", ``Discordance.Proof.posterior_match),
   ("recover_costs", ``Discordance.Proof.recover_costs),
   ("visible_identification", ``Discordance.Proof.visible_identification),
   ("cube_contrast", ``Discordance.Proof.cube_contrast),
   ("active_iff", ``Discordance.Proof.active_iff),
   ("edge_survival", ``Discordance.Proof.edge_survival),
   ("adaptive_equivalence", ``Discordance.Proof.adaptive_equivalence),
   ("active_match", ``Discordance.Proof.active_match),
   ("diagonal_recovery", ``Discordance.Proof.diagonal_recovery),
   ("confidence_stability", ``Discordance.Proof.confidence_stability),
   ("triplet_continuity", ``Discordance.Proof.triplet_continuity)]

meta def solutionResults : List Name :=
  [``Discordance.clock_equation,
   ``Discordance.clock_law,
   ``Discordance.resolvent_span,
   ``Discordance.clock_cutoff,
   ``Discordance.clock_conditional,
   ``Discordance.clock_posterior,
   ``Discordance.triplet_frequency,
   ``Discordance.calibration_range,
   ``Discordance.triplet_recovery,
   ``Discordance.exchange_criterion,
   ``Discordance.triplet_alias,
   ``Discordance.causes_split,
   ``Discordance.causes_law,
   ``Discordance.triplet_attribution,
   ``Discordance.coupling_mismatch_lower,
   ``Discordance.attain_mandatory_mismatch,
   ``Discordance.sharp_bounded_exchange,
   ``Discordance.exchange_interval,
   ``Discordance.binary_cost,
   ``Discordance.binary_concordance_interval,
   ``Discordance.sharp_joint,
   ``Discordance.table_equivalence,
   ``Discordance.table_fraction,
   ``Discordance.sharp_attribution,
   ``Discordance.fixed_attribution,
   ``Discordance.exposure_increment,
   ``Discordance.three_exposure_decay,
   ``Discordance.recover_hazard,
   ``Discordance.two_exposure_alias,
   ``Discordance.two_exposure_law,
   ``Discordance.positive_exposure_ratio_interval,
   ``Discordance.recover_response,
   ``Discordance.recover_contrast,
   ``Discordance.pattern_prob,
   ``Discordance.expected_contrast,
   ``Discordance.observation_sum,
   ``Discordance.mechanism_law,
   ``Discordance.observation_law,
   ``Discordance.attribution_law,
   ``Discordance.separate_weights,
   ``Discordance.spectral_match,
   ``Discordance.panel_match,
   ``Discordance.panel_cutoff,
   ``Discordance.real_cutoff,
   ``Discordance.sampling_lower_bound,
   ``Discordance.rate_locus,
   ``Discordance.matches_law,
   ``Discordance.fits_iff,
   ``Discordance.history_interval,
   ``Discordance.posterior_match,
   ``Discordance.recover_costs,
   ``Discordance.visible_identification,
   ``Discordance.cube_contrast,
   ``Discordance.active_iff,
   ``Discordance.edge_survival,
   ``Discordance.adaptive_equivalence,
   ``Discordance.active_match,
   ``Discordance.diagonal_recovery,
   ``Discordance.confidence_stability,
   ``Discordance.triplet_continuity]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`Discordance).isPrefixOf m && m != `Discordance.Challenge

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
