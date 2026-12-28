module
public meta import Lean.Elab.Command
import all BlobIsomorphism
import all BlobIsomorphism.Align
import all BlobIsomorphism.Comparison
import all BlobIsomorphism.Core
import all BlobIsomorphism.CoreDefs
import all BlobIsomorphism.Cuts
import all BlobIsomorphism.Defs
import all BlobIsomorphism.Encode
import all BlobIsomorphism.EncodeDefs
import all BlobIsomorphism.Geometry
import all BlobIsomorphism.Glue
import all BlobIsomorphism.Main
import all BlobIsomorphism.Orbit
import all BlobIsomorphism.PairDefs
import all BlobIsomorphism.Pairs
import all BlobIsomorphism.Partner
import all BlobIsomorphism.PartnerDefs
import all BlobIsomorphism.Rank
import all BlobIsomorphism.ShapeDefs
import all BlobIsomorphism.Size
import all BlobIsomorphism.Solution
import all BlobIsomorphism.StabilizerDefs
import all BlobIsomorphism.Valence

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
  [("lem:partner", ``BlobIsomorphismProof.cut_undirected),
   ("lem:partner", ``BlobIsomorphismProof.common_pole),
   ("lem:partner", ``BlobIsomorphismProof.partner_laws),
   ("lem:keys", ``BlobIsomorphismProof.nested_bridges),
   ("lem:keys", ``BlobIsomorphismProof.bridge_key_unique),
   ("lem:keys", ``BlobIsomorphismProof.alignment),
   ("lem:keys", ``BlobIsomorphismProof.positions_finite),
   ("lem:keys", ``BlobIsomorphismProof.marked_locked),
   ("thm:glue", ``BlobIsomorphismProof.glue_count),
   ("thm:glue", ``BlobIsomorphismProof.graph_correspondence),
   ("thm:glue", ``BlobIsomorphismProof.graph_count),
   ("lem:geometry", ``BlobIsomorphismProof.blob_connected),
   ("lem:geometry", ``BlobIsomorphismProof.blob_min_degree),
   ("lem:freeze", ``BlobIsomorphismProof.core_bijection),
   ("lem:freeze", ``BlobIsomorphismProof.core_count),
   ("lem:freeze", ``BlobIsomorphismProof.all_locked),
   ("lem:size", ``BlobIsomorphismProof.core_size),
   ("lem:size", ``BlobIsomorphismProof.blob_core_size),
   ("lem:paint", ``BlobIsomorphismProof.painted_bijection),
   ("lem:paint", ``BlobIsomorphismProof.simple_reduction),
   ("lem:degree", ``BlobIsomorphismProof.encoded_simple),
   ("lem:degree", ``BlobIsomorphismProof.encoded_size),
   ("lem:degree", ``BlobIsomorphismProof.encoded_degree),
   ("lem:degree", ``BlobIsomorphismProof.core_trivalent),
   ("lem:degree", ``BlobIsomorphismProof.blob_simple_bound),
   ("thm:decision", ``BlobIsomorphismProof.network_reduction),
   ("thm:decision", ``BlobIsomorphismProof.network_count),
   ("thm:decision", ``BlobIsomorphismProof.input_decision),
   ("thm:decision", ``BlobIsomorphismProof.input_count),
   ("thm:power", ``BlobIsomorphismProof.orbit_step),
   ("thm:power", ``BlobIsomorphismProof.symmetry_power),
   ("thm:power", ``BlobIsomorphismProof.fibre_count),
   ("thm:power", ``BlobIsomorphismProof.blob_symmetry),
   ("thm:power", ``BlobIsomorphismProof.count_exponent),
   ("lem:order", ``BlobIsomorphismProof.disjoint_least_ports),
   ("lem:aux", ``BlobIsomorphismProof.reverse_signs_involution),
   ("lem:aux", ``BlobIsomorphismProof.cycle_count_bound),
   ("lem:aux", ``BlobIsomorphismProof.core_search_bound),
   ("thm:pairs", ``BlobIsomorphismProof.matrix_constraints),
   ("thm:pairs", ``BlobIsomorphismProof.ties_characterize),
   ("thm:pairs", ``BlobIsomorphismProof.pair_count),
   ("thm:width", ``BlobIsomorphismProof.exposed_cell),
   ("thm:width", ``BlobIsomorphismProof.tree_budget)]

elab "#verify_blob" : command => do
  let env ← getEnv
  let included : List Name := [`BlobIsomorphism, `BlobIsomorphism.Align, `BlobIsomorphism.Comparison, `BlobIsomorphism.Core, `BlobIsomorphism.CoreDefs, `BlobIsomorphism.Cuts, `BlobIsomorphism.Defs, `BlobIsomorphism.Encode, `BlobIsomorphism.EncodeDefs, `BlobIsomorphism.Geometry, `BlobIsomorphism.Glue, `BlobIsomorphism.Main, `BlobIsomorphism.Orbit, `BlobIsomorphism.Partner, `BlobIsomorphism.PartnerDefs, `BlobIsomorphism.Rank, `BlobIsomorphism.ShapeDefs, `BlobIsomorphism.Size, `BlobIsomorphism.Solution, `BlobIsomorphism.StabilizerDefs, `BlobIsomorphism.Valence, `BlobIsomorphism.PairDefs, `BlobIsomorphism.Pairs]
  let required : List Name := [`BlobIsomorphism.cut_undirected, `BlobIsomorphism.common_pole, `BlobIsomorphism.partner_laws, `BlobIsomorphism.nested_bridges, `BlobIsomorphism.bridge_key_unique, `BlobIsomorphism.alignment, `BlobIsomorphism.positions_finite, `BlobIsomorphism.marked_locked, `BlobIsomorphism.glue_count, `BlobIsomorphism.graph_correspondence, `BlobIsomorphism.graph_count, `BlobIsomorphism.blob_connected, `BlobIsomorphism.blob_min_degree, `BlobIsomorphism.core_bijection, `BlobIsomorphism.core_count, `BlobIsomorphism.all_locked, `BlobIsomorphism.core_size, `BlobIsomorphism.blob_core_size, `BlobIsomorphism.painted_bijection, `BlobIsomorphism.simple_reduction, `BlobIsomorphism.encoded_simple, `BlobIsomorphism.encoded_size, `BlobIsomorphism.encoded_degree, `BlobIsomorphism.core_trivalent, `BlobIsomorphism.blob_simple_bound, `BlobIsomorphism.network_reduction, `BlobIsomorphism.network_count, `BlobIsomorphism.input_decision, `BlobIsomorphism.input_count, `BlobIsomorphism.orbit_step, `BlobIsomorphism.symmetry_power, `BlobIsomorphism.fibre_count, `BlobIsomorphism.blob_symmetry, `BlobIsomorphism.count_exponent, `BlobIsomorphism.disjoint_least_ports, `BlobIsomorphism.reverse_signs_involution, `BlobIsomorphism.cycle_count_bound, `BlobIsomorphism.core_search_bound, `BlobIsomorphism.matrix_constraints, `BlobIsomorphism.ties_characterize, `BlobIsomorphism.pair_count, `BlobIsomorphism.exposed_cell, `BlobIsomorphism.tree_budget]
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

#verify_blob
