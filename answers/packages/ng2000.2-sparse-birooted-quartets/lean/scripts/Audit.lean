module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all SparseBirooted.Augment
import all SparseBirooted.BalanceDefs
import all SparseBirooted.Block
import all SparseBirooted.Boundary
import all SparseBirooted.CoreDefs
import all SparseBirooted.Cost
import all SparseBirooted.CostDefs
import all SparseBirooted.Defs
import all SparseBirooted.Dense
import all SparseBirooted.DenseDefs
import all SparseBirooted.Expansion
import all SparseBirooted.Incidence
import all SparseBirooted.Kernel
import all SparseBirooted.OrderDefs
import all SparseBirooted.Orders
import all SparseBirooted.Padding
import all SparseBirooted.Prune
import all SparseBirooted.Quantities
import all SparseBirooted.Recurrence
import all SparseBirooted.SearchDefs
import all SparseBirooted.TableDefs
import all SparseBirooted.Tabulate
import all SparseBirooted.Threshold
import all SparseBirooted.Trees
import all SparseBirooted.Solution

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
  [("mem_erase", ``SparseBirooted.mem_erase),
   ("clade_erase", ``SparseBirooted.clade_erase),
   ("unique_erase", ``SparseBirooted.unique_erase),
   ("displays_erase", ``SparseBirooted.displays_erase),
   ("displays_map_inl", ``SparseBirooted.displays_map_inl),
   ("tag_equivalence", ``SparseBirooted.tag_equivalence),
   ("tag_active", ``SparseBirooted.tag_active),
   ("prune_mem", ``SparseBirooted.prune_mem),
   ("prune_clade", ``SparseBirooted.prune_clade),
   ("prune_unique", ``SparseBirooted.prune_unique),
   ("prune_display", ``SparseBirooted.prune_display),
   ("graft_mem", ``SparseBirooted.graft_mem),
   ("graft_unique", ``SparseBirooted.graft_unique),
   ("graft_display", ``SparseBirooted.graft_display),
   ("graft_pair", ``SparseBirooted.graft_pair),
   ("private_quartet", ``SparseBirooted.private_quartet),
   ("unused_taxon", ``SparseBirooted.unused_taxon),
   ("ignore_unused", ``SparseBirooted.ignore_unused),
   ("total_incidence", ``SparseBirooted.total_incidence),
   ("cover_incidence", ``SparseBirooted.cover_incidence),
   ("ordinary_excess", ``SparseBirooted.ordinary_excess),
   ("frequency_identity", ``SparseBirooted.frequency_identity),
   ("joint_bound", ``SparseBirooted.joint_bound),
   ("dropped_private", ``SparseBirooted.dropped_private),
   ("core_records", ``SparseBirooted.core_records),
   ("core_listed", ``SparseBirooted.core_listed),
   ("kernel_iff", ``SparseBirooted.kernel_iff),
   ("kernel_taxa_bound", ``SparseBirooted.kernel_taxa_bound),
   ("kernel_record_bound", ``SparseBirooted.kernel_record_bound),
   ("kernel_size", ``SparseBirooted.kernel_size),
   ("partial_fork", ``SparseBirooted.partial_fork),
   ("partial_display", ``SparseBirooted.partial_display),
   ("split_recurrence", ``SparseBirooted.split_recurrence),
   ("full_display", ``SparseBirooted.full_display),
   ("search_correct", ``SparseBirooted.search_correct),
   ("solve_iff", ``SparseBirooted.solve_iff),
   ("table_entry", ``SparseBirooted.table_entry),
   ("table_correct", ``SparseBirooted.table_correct),
   ("split_count", ``SparseBirooted.split_count),
   ("table_bounds", ``SparseBirooted.table_bounds),
   ("kernel_work", ``SparseBirooted.kernel_work),
   ("balanced_active", ``SparseBirooted.balanced_active),
   ("balanced_nodup", ``SparseBirooted.balanced_nodup),
   ("balanced_single", ``SparseBirooted.balanced_single),
   ("balanced_equivalence", ``SparseBirooted.balanced_equivalence),
   ("balance_size", ``SparseBirooted.balance_size),
   ("balance_frequency", ``SparseBirooted.balance_frequency),
   ("balance_slack", ``SparseBirooted.balance_slack),
   ("balanced_power", ``SparseBirooted.balanced_power),
   ("joint_floor", ``SparseBirooted.joint_floor),
   ("incompatible_splits", ``SparseBirooted.incompatible_splits),
   ("beyond_floor", ``SparseBirooted.beyond_floor),
   ("unique_padTree", ``SparseBirooted.unique_padTree),
   ("display_old", ``SparseBirooted.display_old),
   ("display_new", ``SparseBirooted.display_new),
   ("padding_iff", ``SparseBirooted.padding_iff),
   ("padInput_length", ``SparseBirooted.padInput_length),
   ("padTaxa_length", ``SparseBirooted.padTaxa_length),
   ("common_occurrences", ``SparseBirooted.common_occurrences),
   ("rare_occurrences", ``SparseBirooted.rare_occurrences),
   ("nodup_padTaxa", ``SparseBirooted.nodup_padTaxa),
   ("nodup_padInput", ``SparseBirooted.nodup_padInput),
   ("all_valid", ``SparseBirooted.all_valid),
   ("preserves_birooted", ``SparseBirooted.preserves_birooted),
   ("preserves_exactly_one_root", ``SparseBirooted.preserves_exactly_one_root),
   ("active_padding", ``SparseBirooted.active_padding),
   ("fresh_adjacent", ``SparseBirooted.fresh_adjacent),
   ("connected_padding", ``SparseBirooted.connected_padding),
   ("polynomial_padding", ``SparseBirooted.polynomial_padding),
   ("polynomial_size", ``SparseBirooted.polynomial_size),
   ("ordinary_size", ``SparseBirooted.ordinary_size),
   ("block_length", ``SparseBirooted.block_length),
   ("block_member", ``SparseBirooted.block_member),
   ("block_nodup", ``SparseBirooted.block_nodup),
   ("block_pair", ``SparseBirooted.block_pair),
   ("block_hits", ``SparseBirooted.block_hits),
   ("augment_iff", ``SparseBirooted.augment_iff),
   ("augment_complete", ``SparseBirooted.augment_complete),
   ("augment_many", ``SparseBirooted.augment_many),
   ("dense_length", ``SparseBirooted.dense_length),
   ("dense_records", ``SparseBirooted.dense_records),
   ("dense_active", ``SparseBirooted.dense_active),
   ("dense_nodup", ``SparseBirooted.dense_nodup),
   ("dense_single", ``SparseBirooted.dense_single),
   ("dense_iff", ``SparseBirooted.dense_iff),
   ("dense_rare", ``SparseBirooted.dense_rare),
   ("dense_complete", ``SparseBirooted.dense_complete),
   ("dense_many", ``SparseBirooted.dense_many),
   ("dense_quadratic", ``SparseBirooted.dense_quadratic),
   ("dense_power", ``SparseBirooted.dense_power),
   ("ambient_iff", ``SparseBirooted.ambient_iff),
   ("ambient_power", ``SparseBirooted.ambient_power),
   ("encode_size", ``SparseBirooted.encode_size),
   ("rank_order", ``SparseBirooted.rank_order),
   ("encode_sound", ``SparseBirooted.encode_sound),
   ("encode_complete", ``SparseBirooted.encode_complete),
   ("betweenness_iff", ``SparseBirooted.betweenness_iff)]

meta def solutionResults : List Name :=
  [``SparseBirootedChallenge.mem_erase,
   ``SparseBirootedChallenge.clade_erase,
   ``SparseBirootedChallenge.unique_erase,
   ``SparseBirootedChallenge.displays_erase,
   ``SparseBirootedChallenge.displays_map_inl,
   ``SparseBirootedChallenge.tag_equivalence,
   ``SparseBirootedChallenge.tag_active,
   ``SparseBirootedChallenge.prune_mem,
   ``SparseBirootedChallenge.prune_clade,
   ``SparseBirootedChallenge.prune_unique,
   ``SparseBirootedChallenge.prune_display,
   ``SparseBirootedChallenge.graft_mem,
   ``SparseBirootedChallenge.graft_unique,
   ``SparseBirootedChallenge.graft_display,
   ``SparseBirootedChallenge.graft_pair,
   ``SparseBirootedChallenge.private_quartet,
   ``SparseBirootedChallenge.unused_taxon,
   ``SparseBirootedChallenge.ignore_unused,
   ``SparseBirootedChallenge.total_incidence,
   ``SparseBirootedChallenge.cover_incidence,
   ``SparseBirootedChallenge.ordinary_excess,
   ``SparseBirootedChallenge.frequency_identity,
   ``SparseBirootedChallenge.joint_bound,
   ``SparseBirootedChallenge.dropped_private,
   ``SparseBirootedChallenge.core_records,
   ``SparseBirootedChallenge.core_listed,
   ``SparseBirootedChallenge.kernel_iff,
   ``SparseBirootedChallenge.kernel_taxa_bound,
   ``SparseBirootedChallenge.kernel_record_bound,
   ``SparseBirootedChallenge.kernel_size,
   ``SparseBirootedChallenge.partial_fork,
   ``SparseBirootedChallenge.partial_display,
   ``SparseBirootedChallenge.split_recurrence,
   ``SparseBirootedChallenge.full_display,
   ``SparseBirootedChallenge.search_correct,
   ``SparseBirootedChallenge.solve_iff,
   ``SparseBirootedChallenge.table_entry,
   ``SparseBirootedChallenge.table_correct,
   ``SparseBirootedChallenge.split_count,
   ``SparseBirootedChallenge.table_bounds,
   ``SparseBirootedChallenge.kernel_work,
   ``SparseBirootedChallenge.balanced_active,
   ``SparseBirootedChallenge.balanced_nodup,
   ``SparseBirootedChallenge.balanced_single,
   ``SparseBirootedChallenge.balanced_equivalence,
   ``SparseBirootedChallenge.balance_size,
   ``SparseBirootedChallenge.balance_frequency,
   ``SparseBirootedChallenge.balance_slack,
   ``SparseBirootedChallenge.balanced_power,
   ``SparseBirootedChallenge.joint_floor,
   ``SparseBirootedChallenge.incompatible_splits,
   ``SparseBirootedChallenge.beyond_floor,
   ``SparseBirootedChallenge.unique_padTree,
   ``SparseBirootedChallenge.display_old,
   ``SparseBirootedChallenge.display_new,
   ``SparseBirootedChallenge.padding_iff,
   ``SparseBirootedChallenge.padInput_length,
   ``SparseBirootedChallenge.padTaxa_length,
   ``SparseBirootedChallenge.common_occurrences,
   ``SparseBirootedChallenge.rare_occurrences,
   ``SparseBirootedChallenge.nodup_padTaxa,
   ``SparseBirootedChallenge.nodup_padInput,
   ``SparseBirootedChallenge.all_valid,
   ``SparseBirootedChallenge.preserves_birooted,
   ``SparseBirootedChallenge.preserves_exactly_one_root,
   ``SparseBirootedChallenge.active_padding,
   ``SparseBirootedChallenge.fresh_adjacent,
   ``SparseBirootedChallenge.connected_padding,
   ``SparseBirootedChallenge.polynomial_padding,
   ``SparseBirootedChallenge.polynomial_size,
   ``SparseBirootedChallenge.ordinary_size,
   ``SparseBirootedChallenge.block_length,
   ``SparseBirootedChallenge.block_member,
   ``SparseBirootedChallenge.block_nodup,
   ``SparseBirootedChallenge.block_pair,
   ``SparseBirootedChallenge.block_hits,
   ``SparseBirootedChallenge.augment_iff,
   ``SparseBirootedChallenge.augment_complete,
   ``SparseBirootedChallenge.augment_many,
   ``SparseBirootedChallenge.dense_length,
   ``SparseBirootedChallenge.dense_records,
   ``SparseBirootedChallenge.dense_active,
   ``SparseBirootedChallenge.dense_nodup,
   ``SparseBirootedChallenge.dense_single,
   ``SparseBirootedChallenge.dense_iff,
   ``SparseBirootedChallenge.dense_rare,
   ``SparseBirootedChallenge.dense_complete,
   ``SparseBirootedChallenge.dense_many,
   ``SparseBirootedChallenge.dense_quadratic,
   ``SparseBirootedChallenge.dense_power,
   ``SparseBirootedChallenge.ambient_iff,
   ``SparseBirootedChallenge.ambient_power,
   ``SparseBirootedChallenge.encode_size,
   ``SparseBirootedChallenge.rank_order,
   ``SparseBirootedChallenge.encode_sound,
   ``SparseBirootedChallenge.encode_complete,
   ``SparseBirootedChallenge.betweenness_iff]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`SparseBirooted).isPrefixOf m && m != `SparseBirooted.Challenge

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
