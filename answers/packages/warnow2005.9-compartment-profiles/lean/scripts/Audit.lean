module
public meta import Lean.Elab.Command
public meta import Lean.DocString
import all CompartmentProfiles.Anchor
import all CompartmentProfiles.BlockDefs
import all CompartmentProfiles.Blocks
import all CompartmentProfiles.Boxes
import all CompartmentProfiles.Coordinates
import all CompartmentProfiles.Defs
import all CompartmentProfiles.Examples
import all CompartmentProfiles.Factor
import all CompartmentProfiles.Fitch
import all CompartmentProfiles.FitchDefs
import all CompartmentProfiles.Metric
import all CompartmentProfiles.Obstruction
import all CompartmentProfiles.Reference
import all CompartmentProfiles.ReferenceDefs
import all CompartmentProfiles.Scenario
import all CompartmentProfiles.Sharp
import all CompartmentProfiles.Statements
import all CompartmentProfiles.TargetDefs
import all CompartmentProfiles
import all CompartmentProfiles.Solution

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("eliminate", ``CompartmentProfilesProof.compartment_minima),
   ("metric", ``CompartmentProfilesProof.metric_placeholder_iff),
   ("metric", ``CompartmentProfilesProof.unit_root_set_exact),
   ("single", ``CompartmentProfilesProof.archetype_quartet_reversal),
   ("observe", ``CompartmentProfilesProof.envelope_triangle),
   ("observe", ``CompartmentProfilesProof.exterior_one_leaf),
   ("observe", ``CompartmentProfilesProof.exterior_observes_envelope),
   ("relax", ``CompartmentProfilesProof.coordinate_relaxation),
   ("relax", ``CompartmentProfilesProof.local_choice_bound),
   ("relax", ``CompartmentProfilesProof.local_choice_sharp),
   ("relax", ``CompartmentProfilesProof.unit_coordinate),
   ("boxes", ``CompartmentProfilesProof.unit_box_criterion),
   ("boxes", ``CompartmentProfilesProof.common_offset_terminal),
   ("two", ``CompartmentProfilesProof.smallest_binary_coupling),
   ("many", ``CompartmentProfilesProof.external_profile),
   ("many", ``CompartmentProfilesProof.private_block_scores),
   ("many", ``CompartmentProfilesProof.explicit_profile_list_requires_every_topology),
   ("many", ``CompartmentProfilesProof.block_factorization),
   ("obstruction", ``CompartmentProfilesProof.crossing_values),
   ("obstruction", ``CompartmentProfilesProof.additive_diameter),
   ("obstruction", ``CompartmentProfilesProof.additive_list_lower),
   ("obstruction", ``CompartmentProfilesProof.approximate_list_lower),
   ("obstruction", ``CompartmentProfilesProof.additive_list_upper),
   ("anchor", ``CompartmentProfilesProof.anchored_envelope),
   ("anchor", ``CompartmentProfilesProof.anchor_recovery),
   ("anchor", ``CompartmentProfilesProof.anchored_list_lower),
   ("uniform", ``CompartmentProfilesProof.single_profile_lower),
   ("uniform", ``CompartmentProfilesProof.single_profile_upper),
   ("overlap", ``CompartmentProfilesProof.overlapping_quartets),
   ("fold", ``CompartmentProfilesProof.fitch_message),
   ("fold", ``CompartmentProfilesProof.backbone_score)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/CompartmentProfiles/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``CompartmentProfiles.compartment_minima,
   ``CompartmentProfiles.metric_placeholder_iff,
   ``CompartmentProfiles.unit_root_set_exact,
   ``CompartmentProfiles.archetype_quartet_reversal,
   ``CompartmentProfiles.envelope_triangle,
   ``CompartmentProfiles.exterior_one_leaf,
   ``CompartmentProfiles.exterior_observes_envelope,
   ``CompartmentProfiles.coordinate_relaxation,
   ``CompartmentProfiles.local_choice_bound,
   ``CompartmentProfiles.local_choice_sharp,
   ``CompartmentProfiles.unit_coordinate,
   ``CompartmentProfiles.unit_box_criterion,
   ``CompartmentProfiles.common_offset_terminal,
   ``CompartmentProfiles.smallest_binary_coupling,
   ``CompartmentProfiles.external_profile,
   ``CompartmentProfiles.private_block_scores,
   ``CompartmentProfiles.explicit_profile_list_requires_every_topology,
   ``CompartmentProfiles.block_factorization,
   ``CompartmentProfiles.crossing_values,
   ``CompartmentProfiles.additive_diameter,
   ``CompartmentProfiles.additive_list_lower,
   ``CompartmentProfiles.approximate_list_lower,
   ``CompartmentProfiles.additive_list_upper,
   ``CompartmentProfiles.anchored_envelope,
   ``CompartmentProfiles.anchor_recovery,
   ``CompartmentProfiles.anchored_list_lower,
   ``CompartmentProfiles.single_profile_lower,
   ``CompartmentProfiles.single_profile_upper,
   ``CompartmentProfiles.overlapping_quartets,
   ``CompartmentProfiles.fitch_message,
   ``CompartmentProfiles.backbone_score]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Library and Solution modules participating in the audit. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`CompartmentProfiles).isPrefixOf m && m != `CompartmentProfiles.Challenge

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

/-- The numbered results that the proof of `root` uses: those reached from it through constants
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

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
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
  if library.isEmpty then throwError "No library declarations found"
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "None" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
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
