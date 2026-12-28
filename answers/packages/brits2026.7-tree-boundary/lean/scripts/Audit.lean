module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all BoundaryTrees.Assembly
import all BoundaryTrees.Atom
import all BoundaryTrees.Backbone
import all BoundaryTrees.Blocks
import all BoundaryTrees.Bridge
import all BoundaryTrees.Canopy
import all BoundaryTrees.Ceiling
import all BoundaryTrees.Channels
import all BoundaryTrees.Character
import all BoundaryTrees.Classes
import all BoundaryTrees.Compact
import all BoundaryTrees.Connectors
import all BoundaryTrees.Coordinates
import all BoundaryTrees.Cycles
import all BoundaryTrees.Defs
import all BoundaryTrees.Examples
import all BoundaryTrees.Extraction
import all BoundaryTrees.Faces
import all BoundaryTrees.FiveLaws
import all BoundaryTrees.FiveLayout
import all BoundaryTrees.Freedom
import all BoundaryTrees.Global
import all BoundaryTrees.Intersection
import all BoundaryTrees.Isolation
import all BoundaryTrees.JC
import all BoundaryTrees.Klein
import all BoundaryTrees.Local
import all BoundaryTrees.LocalQuad
import all BoundaryTrees.LocalStar
import all BoundaryTrees.Marginals
import all BoundaryTrees.Mimicry
import all BoundaryTrees.Mixture
import all BoundaryTrees.Necessary
import all BoundaryTrees.Network
import all BoundaryTrees.NoPair
import all BoundaryTrees.NonTree
import all BoundaryTrees.Outside
import all BoundaryTrees.Ports
import all BoundaryTrees.Powers
import all BoundaryTrees.Profiles
import all BoundaryTrees.Rates
import all BoundaryTrees.Reduction
import all BoundaryTrees.Replace
import all BoundaryTrees.Scale
import all BoundaryTrees.Shapes
import all BoundaryTrees.Stochastic
import all BoundaryTrees.Sufficient
import all BoundaryTrees.Sun
import all BoundaryTrees.SunResult
import all BoundaryTrees.Support
import all BoundaryTrees.Switch
import all BoundaryTrees.Tests
import all BoundaryTrees.Translation
import all BoundaryTrees.Tree
import all BoundaryTrees.Walsh
import all BoundaryTrees
import all BoundaryTrees.Solution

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
  [("invert", ``BoundaryTrees.Proof.invert),
   ("signal", ``BoundaryTrees.Proof.signal),
   ("powers", ``BoundaryTrees.Proof.powers),
   ("extract", ``BoundaryTrees.Proof.extract),
   ("contrast", ``BoundaryTrees.Proof.contrast),
   ("scale", ``BoundaryTrees.Proof.scale),
   ("meeting", ``BoundaryTrees.Proof.meeting),
   ("fits", ``BoundaryTrees.Proof.fits),
   ("slices", ``BoundaryTrees.Proof.slices),
   ("bridge", ``BoundaryTrees.Proof.bridge),
   ("factors", ``BoundaryTrees.Proof.factors),
   ("jc_peak", ``BoundaryTrees.Proof.jc_peak),
   ("k2_peak", ``BoundaryTrees.Proof.k2_peak),
   ("k3_peak", ``BoundaryTrees.Proof.k3_peak),
   ("greatest", ``BoundaryTrees.Proof.greatest),
   ("noise", ``BoundaryTrees.Proof.noise),
   ("mix", ``BoundaryTrees.Proof.mix),
   ("scores", ``BoundaryTrees.Proof.scores),
   ("regions", ``BoundaryTrees.Proof.regions),
   ("overlap", ``BoundaryTrees.Proof.overlap),
   ("explain", ``BoundaryTrees.Proof.explain),
   ("new_points", ``BoundaryTrees.Proof.new_points),
   ("local_size", ``BoundaryTrees.Proof.local_size),
   ("compact", ``BoundaryTrees.Proof.compact),
   ("intersects", ``BoundaryTrees.Proof.intersects),
   ("carry", ``BoundaryTrees.Proof.carry),
   ("classes", ``BoundaryTrees.Proof.classes),
   ("blind", ``BoundaryTrees.Proof.blind),
   ("faces", ``BoundaryTrees.Proof.faces),
   ("new_face", ``BoundaryTrees.Proof.new_face),
   ("tree_unique", ``BoundaryTrees.Proof.tree_unique),
   ("supported_tree_comparison", ``BoundaryTrees.Proof.supported_tree_comparison),
   ("target", ``BoundaryTrees.Proof.target),
   ("tree_intersection", ``BoundaryTrees.Proof.tree_intersection),
   ("any_tree", ``BoundaryTrees.Proof.any_tree),
   ("triple", ``BoundaryTrees.Proof.triple),
   ("quartet", ``BoundaryTrees.Proof.quartet),
   ("three_port_boundary", ``BoundaryTrees.Proof.three_port_boundary),
   ("three_port_connectors", ``BoundaryTrees.Proof.three_port_connectors),
   ("pendant", ``BoundaryTrees.Proof.pendant),
   ("two_nonidentity_backbone_obstruction", ``BoundaryTrees.Proof.two_nonidentity_backbone_obstruction),
   ("separation", ``BoundaryTrees.Proof.separation),
   ("translation", ``BoundaryTrees.Proof.translation),
   ("isolate_cycle", ``BoundaryTrees.Proof.isolate_cycle),
   ("local_test", ``BoundaryTrees.Proof.local_test),
   ("no_strict", ``BoundaryTrees.Proof.no_strict),
   ("reduces", ``BoundaryTrees.Proof.reduces),
   ("replace", ``BoundaryTrees.Proof.replace),
   ("assembly", ``BoundaryTrees.Proof.assembly),
   ("specified", ``BoundaryTrees.Proof.specified),
   ("criterion", ``BoundaryTrees.Proof.criterion),
   ("lift", ``BoundaryTrees.Proof.lift),
   ("jc", ``BoundaryTrees.Proof.jc),
   ("displayed", ``BoundaryTrees.Proof.displayed),
   ("sunlet", ``BoundaryTrees.Proof.sunlet),
   ("non_tree", ``BoundaryTrees.Proof.non_tree)]

meta def solutionResults : List Name :=
  [``BoundaryTreesChallenge.invert,
   ``BoundaryTreesChallenge.signal,
   ``BoundaryTreesChallenge.powers,
   ``BoundaryTreesChallenge.extract,
   ``BoundaryTreesChallenge.contrast,
   ``BoundaryTreesChallenge.scale,
   ``BoundaryTreesChallenge.meeting,
   ``BoundaryTreesChallenge.fits,
   ``BoundaryTreesChallenge.slices,
   ``BoundaryTreesChallenge.bridge,
   ``BoundaryTreesChallenge.factors,
   ``BoundaryTreesChallenge.jc_peak,
   ``BoundaryTreesChallenge.k2_peak,
   ``BoundaryTreesChallenge.k3_peak,
   ``BoundaryTreesChallenge.greatest,
   ``BoundaryTreesChallenge.noise,
   ``BoundaryTreesChallenge.mix,
   ``BoundaryTreesChallenge.scores,
   ``BoundaryTreesChallenge.regions,
   ``BoundaryTreesChallenge.overlap,
   ``BoundaryTreesChallenge.explain,
   ``BoundaryTreesChallenge.new_points,
   ``BoundaryTreesChallenge.local_size,
   ``BoundaryTreesChallenge.compact,
   ``BoundaryTreesChallenge.intersects,
   ``BoundaryTreesChallenge.carry,
   ``BoundaryTreesChallenge.classes,
   ``BoundaryTreesChallenge.blind,
   ``BoundaryTreesChallenge.faces,
   ``BoundaryTreesChallenge.new_face,
   ``BoundaryTreesChallenge.tree_unique,
   ``BoundaryTreesChallenge.supported_tree_comparison,
   ``BoundaryTreesChallenge.target,
   ``BoundaryTreesChallenge.tree_intersection,
   ``BoundaryTreesChallenge.any_tree,
   ``BoundaryTreesChallenge.triple,
   ``BoundaryTreesChallenge.quartet,
   ``BoundaryTreesChallenge.three_port_boundary,
   ``BoundaryTreesChallenge.three_port_connectors,
   ``BoundaryTreesChallenge.pendant,
   ``BoundaryTreesChallenge.two_nonidentity_backbone_obstruction,
   ``BoundaryTreesChallenge.separation,
   ``BoundaryTreesChallenge.translation,
   ``BoundaryTreesChallenge.isolate_cycle,
   ``BoundaryTreesChallenge.local_test,
   ``BoundaryTreesChallenge.no_strict,
   ``BoundaryTreesChallenge.reduces,
   ``BoundaryTreesChallenge.replace,
   ``BoundaryTreesChallenge.assembly,
   ``BoundaryTreesChallenge.specified,
   ``BoundaryTreesChallenge.criterion,
   ``BoundaryTreesChallenge.lift,
   ``BoundaryTreesChallenge.jc,
   ``BoundaryTreesChallenge.displayed,
   ``BoundaryTreesChallenge.sunlet,
   ``BoundaryTreesChallenge.non_tree]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`BoundaryTrees).isPrefixOf m && m != `BoundaryTrees.Challenge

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
