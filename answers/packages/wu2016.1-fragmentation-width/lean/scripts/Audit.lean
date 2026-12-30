module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all Fragmentation.Advance
import all Fragmentation.Aggregation
import all Fragmentation.Assembly
import all Fragmentation.Calendar
import all Fragmentation.Clock
import all Fragmentation.ClockDefs
import all Fragmentation.Defs
import all Fragmentation.Fits
import all Fragmentation.Fuse
import all Fragmentation.Histories
import all Fragmentation.KernelDefs
import all Fragmentation.Main
import all Fragmentation.Moments
import all Fragmentation.Rows
import all Fragmentation.Schedule
import all Fragmentation.Series
import all Fragmentation.Shuffle
import all Fragmentation.SizeDefs
import all Fragmentation.StateBound
import all Fragmentation.Tensor
import all Fragmentation.TensorDefs
import all Fragmentation.TreeDefs
import all Fragmentation.Witness
import all Fragmentation.Solution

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
  [("first_event_size", ``Fragmentation.Shape.next_size),
   ("first_event_history", ``Fragmentation.Shape.hist_next),
   ("finite_history_transfer", ``Fragmentation.finite_history_transfer),
   ("branch_transfer", ``Fragmentation.branch_transfer),
   ("assembly_counts", ``Fragmentation.counts_assemble),
   ("assembly_weight", ``Fragmentation.assembly_weight),
   ("exact_compression", ``Fragmentation.exact_compression),
   ("likelihood_exact", ``Fragmentation.likelihood_exact),
   ("history_weight_unique", ``Fragmentation.history_weight_unique),
   ("clock_integral", ``Fragmentation.clock_integral),
   ("history_integral", ``Fragmentation.history_integral),
   ("stop_early", ``Fragmentation.stop_early),
   ("root_history", ``Fragmentation.root_history),
   ("root_coefficients", ``Fragmentation.root_coefficients),
   ("single_root", ``Fragmentation.single_root),
   ("unequal_weights", ``Fragmentation.unequal_weights),
   ("shuffle", ``Fragmentation.shuffle),
   ("state_count", ``Fragmentation.state_count),
   ("volume_le_active_power", ``Fragmentation.volume_le_active_power),
   ("work_bound", ``Fragmentation.work_bound),
   ("tagged_series", ``Fragmentation.tagged_series),
   ("moment_identity", ``Fragmentation.moment_identity),
   ("kernel_moment", ``Fragmentation.kernel_moment),
   ("branch_separation", ``Fragmentation.branch_separation),
   ("read_step", ``Fragmentation.read_step),
   ("read_fuse", ``Fragmentation.read_fuse),
   ("tensor_plan", ``Fragmentation.tensor_plan),
   ("mass_combine", ``Fragmentation.mass_combine),
   ("mass_advance", ``Fragmentation.mass_advance),
   ("mass_pack", ``Fragmentation.mass_pack),
   ("schedule_exact", ``Fragmentation.schedule_exact),
   ("schedule_likelihood", ``Fragmentation.schedule_likelihood),
   ("duration_exact", ``Fragmentation.duration_exact),
   ("calendar_likelihood", ``Fragmentation.calendar_likelihood),
   ("schedule_fits", ``Fragmentation.schedule_fits),
   ("packed_bound", ``Fragmentation.packed_bound),
   ("scheduled_bound", ``Fragmentation.scheduled_bound),
   ("wide_example", ``Fragmentation.wide_example)]

meta def solutionResults : List Name :=
  [``FragmentationChallenge.first_event_size,
   ``FragmentationChallenge.first_event_history,
   ``FragmentationChallenge.finite_history_transfer,
   ``FragmentationChallenge.branch_transfer,
   ``FragmentationChallenge.assembly_counts,
   ``FragmentationChallenge.assembly_weight,
   ``FragmentationChallenge.exact_compression,
   ``FragmentationChallenge.likelihood_exact,
   ``FragmentationChallenge.history_weight_unique,
   ``FragmentationChallenge.clock_integral,
   ``FragmentationChallenge.history_integral,
   ``FragmentationChallenge.stop_early,
   ``FragmentationChallenge.root_history,
   ``FragmentationChallenge.root_coefficients,
   ``FragmentationChallenge.single_root,
   ``FragmentationChallenge.unequal_weights,
   ``FragmentationChallenge.shuffle,
   ``FragmentationChallenge.state_count,
   ``FragmentationChallenge.volume_le_active_power,
   ``FragmentationChallenge.work_bound,
   ``FragmentationChallenge.tagged_series,
   ``FragmentationChallenge.moment_identity,
   ``FragmentationChallenge.kernel_moment,
   ``FragmentationChallenge.branch_separation,
   ``FragmentationChallenge.read_step,
   ``FragmentationChallenge.read_fuse,
   ``FragmentationChallenge.tensor_plan,
   ``FragmentationChallenge.mass_combine,
   ``FragmentationChallenge.mass_advance,
   ``FragmentationChallenge.mass_pack,
   ``FragmentationChallenge.schedule_exact,
   ``FragmentationChallenge.schedule_likelihood,
   ``FragmentationChallenge.duration_exact,
   ``FragmentationChallenge.calendar_likelihood,
   ``FragmentationChallenge.schedule_fits,
   ``FragmentationChallenge.packed_bound,
   ``FragmentationChallenge.scheduled_bound,
   ``FragmentationChallenge.wide_example]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`Fragmentation).isPrefixOf m && m != `Fragmentation.Challenge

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
