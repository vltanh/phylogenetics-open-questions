module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all FixedTierMixing.ActionDefs
import all FixedTierMixing.Arcs
import all FixedTierMixing.Bijection
import all FixedTierMixing.Blocks
import all FixedTierMixing.BoundDefs
import all FixedTierMixing.Branches
import all FixedTierMixing.ChainDefs
import all FixedTierMixing.ChargedDisplay
import all FixedTierMixing.Charges
import all FixedTierMixing.CodeDefs
import all FixedTierMixing.Comparison
import all FixedTierMixing.Congestion
import all FixedTierMixing.DeadBranch
import all FixedTierMixing.Decay
import all FixedTierMixing.Defs
import all FixedTierMixing.Dirichlet
import all FixedTierMixing.Display
import all FixedTierMixing.EditDefs
import all FixedTierMixing.Encoding
import all FixedTierMixing.Estimates
import all FixedTierMixing.Exchange
import all FixedTierMixing.ForkDefs
import all FixedTierMixing.Green
import all FixedTierMixing.GrowthDefs
import all FixedTierMixing.Harmonic
import all FixedTierMixing.Height
import all FixedTierMixing.Incidence
import all FixedTierMixing.Insertion
import all FixedTierMixing.LayerCost
import all FixedTierMixing.LayerDefs
import all FixedTierMixing.LayerMixing
import all FixedTierMixing.Leaf
import all FixedTierMixing.Lift
import all FixedTierMixing.Lower
import all FixedTierMixing.Main
import all FixedTierMixing.Marked
import all FixedTierMixing.MarkerDefs
import all FixedTierMixing.Metropolis
import all FixedTierMixing.Mixing
import all FixedTierMixing.Moments
import all FixedTierMixing.Network
import all FixedTierMixing.NetworkDefs
import all FixedTierMixing.Path
import all FixedTierMixing.Peaks
import all FixedTierMixing.Pendant
import all FixedTierMixing.Placing
import all FixedTierMixing.Portal
import all FixedTierMixing.Product
import all FixedTierMixing.ProductDefs
import all FixedTierMixing.Protected
import all FixedTierMixing.Ratio
import all FixedTierMixing.Recover
import all FixedTierMixing.Regraft
import all FixedTierMixing.Renaming
import all FixedTierMixing.Return
import all FixedTierMixing.Rooted
import all FixedTierMixing.Rotation
import all FixedTierMixing.RotationDefs
import all FixedTierMixing.RouteDefs
import all FixedTierMixing.Safe
import all FixedTierMixing.Sampler
import all FixedTierMixing.Shrink
import all FixedTierMixing.Simulation
import all FixedTierMixing.SlotBounds
import all FixedTierMixing.SlotDefs
import all FixedTierMixing.Small
import all FixedTierMixing.Surject
import all FixedTierMixing.Tensor
import all FixedTierMixing.Trace
import all FixedTierMixing.TraceDefs
import all FixedTierMixing.Transfer
import all FixedTierMixing.Tube
import all FixedTierMixing.WaitDefs
import all FixedTierMixing.Walk
import all FixedTierMixing.Warm
import all FixedTierMixing.WarmMixing
import all FixedTierMixing
import all FixedTierMixing.Solution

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

/-- Declarations corresponding to numbered results in the paper. -/
meta def paperResults : List (String × Name) :=
  [("code_unique", ``FixedTierMixing.Proof.code_unique),
   ("tree_embedding", ``FixedTierMixing.Proof.tree_embedding),
   ("marker_cherry", ``FixedTierMixing.Proof.marker_cherry),
   ("charged_display", ``FixedTierMixing.Proof.charged_display),
   ("coordinate_variance", ``FixedTierMixing.Proof.coordinate_variance),
   ("route_comparison", ``FixedTierMixing.Proof.route_comparison),
   ("master_comparison", ``FixedTierMixing.Proof.master_comparison),
   ("routed_card", ``FixedTierMixing.Proof.routed_card),
   ("hazard_bound", ``FixedTierMixing.Proof.hazard_bound),
   ("reversible_decay", ``FixedTierMixing.Proof.reversible_decay),
   ("hitting_exists", ``FixedTierMixing.Proof.hitting_exists),
   ("display_variance", ``FixedTierMixing.Proof.display_variance),
   ("layer_comparison", ``FixedTierMixing.Proof.layer_comparison),
   ("encoded_tree", ``FixedTierMixing.Proof.encoded_tree),
   ("code_path", ``FixedTierMixing.Proof.code_path),
   ("metropolis_weight_symmetric", ``FixedTierMixing.Proof.metropolis_weight_symmetric),
   ("degree_ball_bound", ``FixedTierMixing.Proof.degree_ball_bound),
   ("path_energy", ``FixedTierMixing.Proof.path_energy),
   ("root_transport_congestion", ``FixedTierMixing.Proof.root_transport_congestion),
   ("master_variance_comparison", ``FixedTierMixing.Proof.master_variance_comparison),
   ("simple_tier_density", ``FixedTierMixing.Proof.simple_tier_density),
   ("trace_gap_comparison", ``FixedTierMixing.Proof.trace_gap_comparison),
   ("hitting_rows", ``FixedTierMixing.Proof.hitting_rows),
   ("layers_cost", ``FixedTierMixing.Proof.layers_cost),
   ("layer_mixing", ``FixedTierMixing.Proof.layer_mixing),
   ("tree_comparison", ``FixedTierMixing.Proof.tree_comparison),
   ("mh_bottleneck", ``FixedTierMixing.Proof.mh_bottleneck),
   ("marked_paths", ``FixedTierMixing.Proof.marked_paths),
   ("metropolis_law", ``FixedTierMixing.Proof.metropolis_law),
   ("flow_floor", ``FixedTierMixing.Proof.flow_floor),
   ("tv_decay", ``FixedTierMixing.Proof.tv_decay),
   ("tv_mixing", ``FixedTierMixing.Proof.tv_mixing),
   ("network_bound", ``FixedTierMixing.Proof.network_bound),
   ("localized_path", ``FixedTierMixing.Proof.localized_path),
   ("two_peaks", ``FixedTierMixing.Proof.two_peaks),
   ("pendant_head", ``FixedTierMixing.Proof.pendant_head),
   ("pendant_tail", ``FixedTierMixing.Proof.pendant_tail),
   ("pendant_cover", ``FixedTierMixing.Proof.pendant_cover),
   ("staged_layers", ``FixedTierMixing.Proof.staged_layers),
   ("embedded_variance", ``FixedTierMixing.Proof.embedded_variance),
   ("product_comparison", ``FixedTierMixing.Proof.product_comparison),
   ("product_mixing", ``FixedTierMixing.Proof.product_mixing),
   ("preserve_fork", ``FixedTierMixing.Proof.preserve_fork),
   ("ratio_obstruction", ``FixedTierMixing.Proof.ratio_obstruction),
   ("coordinate_path", ``FixedTierMixing.Proof.coordinate_path),
   ("expected_return", ``FixedTierMixing.Proof.expected_return),
   ("rotation_bound", ``FixedTierMixing.Proof.rotation_bound),
   ("marker_hazards", ``FixedTierMixing.Proof.marker_hazards),
   ("proposal_law", ``FixedTierMixing.Proof.proposal_law),
   ("sampler_mixing", ``FixedTierMixing.Proof.sampler_mixing),
   ("simulate_comparison", ``FixedTierMixing.Proof.simulate_comparison),
   ("short_staging", ``FixedTierMixing.Proof.short_staging),
   ("tree_codes", ``FixedTierMixing.Proof.tree_codes),
   ("product_variance", ``FixedTierMixing.Proof.product_variance),
   ("induced_comparison", ``FixedTierMixing.Proof.induced_comparison),
   ("mh_mixing", ``FixedTierMixing.Proof.mh_mixing),
   ("density_burn", ``FixedTierMixing.Proof.density_burn),
   ("warm_mixing", ``FixedTierMixing.Proof.warm_mixing)]

meta def solutionResults : List Name :=
  [``FixedTierMixing.metropolis_weight_symmetric,
   ``FixedTierMixing.degree_ball_bound,
   ``FixedTierMixing.path_energy,
   ``FixedTierMixing.root_transport_congestion,
   ``FixedTierMixing.master_variance_comparison,
   ``FixedTierMixing.simple_tier_density,
   ``FixedTierMixing.trace_gap_comparison,
   ``FixedTierMixing.metropolis_law,
   ``FixedTierMixing.flow_floor,
   ``FixedTierMixing.reversible_decay,
   ``FixedTierMixing.tv_decay,
   ``FixedTierMixing.tv_mixing,
   ``FixedTierMixing.localized_path,
   ``FixedTierMixing.routed_card,
   ``FixedTierMixing.tree_comparison,
   ``FixedTierMixing.route_comparison,
   ``FixedTierMixing.master_comparison,
   ``FixedTierMixing.mh_mixing,
   ``FixedTierMixing.simulate_comparison,
   ``FixedTierMixing.mh_bottleneck,
   ``FixedTierMixing.two_peaks,
   ``FixedTierMixing.hitting_exists,
   ``FixedTierMixing.hitting_rows,
   ``FixedTierMixing.expected_return,
   ``FixedTierMixing.induced_comparison,
   ``FixedTierMixing.coordinate_path,
   ``FixedTierMixing.encoded_tree,
   ``FixedTierMixing.code_path,
   ``FixedTierMixing.code_unique,
   ``FixedTierMixing.tree_embedding,
   ``FixedTierMixing.tree_codes,
   ``FixedTierMixing.hazard_bound,
   ``FixedTierMixing.marker_hazards,
   ``FixedTierMixing.marker_cherry,
   ``FixedTierMixing.preserve_fork,
   ``FixedTierMixing.pendant_head,
   ``FixedTierMixing.pendant_tail,
   ``FixedTierMixing.product_variance,
   ``FixedTierMixing.embedded_variance,
   ``FixedTierMixing.product_comparison,
   ``FixedTierMixing.product_mixing,
   ``FixedTierMixing.pendant_cover,
   ``FixedTierMixing.short_staging,
   ``FixedTierMixing.network_bound,
   ``FixedTierMixing.staged_layers,
   ``FixedTierMixing.layers_cost,
   ``FixedTierMixing.display_variance,
   ``FixedTierMixing.layer_comparison,
   ``FixedTierMixing.layer_mixing,
   ``FixedTierMixing.proposal_law,
   ``FixedTierMixing.coordinate_variance,
   ``FixedTierMixing.charged_display,
   ``FixedTierMixing.marked_paths,
   ``FixedTierMixing.rotation_bound,
   ``FixedTierMixing.density_burn,
   ``FixedTierMixing.warm_mixing,
   ``FixedTierMixing.ratio_obstruction,
   ``FixedTierMixing.sampler_mixing]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`FixedTierMixing).isPrefixOf m && m != `FixedTierMixing.Challenge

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
  -- Record each result label and the statements it uses.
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
