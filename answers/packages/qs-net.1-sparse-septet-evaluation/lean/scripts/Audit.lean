module
public meta import Lean.Elab.Command
import all SparseSeptet
import all SparseSeptet.BlockDefs
import all SparseSeptet.Defs
import all SparseSeptet.Full
import all SparseSeptet.FullDefs
import all SparseSeptet.Levels
import all SparseSeptet.Main
import all SparseSeptet.Reconstruct
import all SparseSeptet.Restriction
import all SparseSeptet.Seeds
import all SparseSeptet.Solution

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
  [("lem:zero", ``SparseSeptet.all_sextet_supports_six),
   ("lem:zero", ``SparseSeptet.row_keys_valid),
   ("lem:zero", ``SparseSeptet.star_keys_valid),
   ("lem:zero", ``SparseSeptet.map_key_support),
   ("lem:zero", ``SparseSeptet.mapped_support_six),
   ("lem:zero", ``SparseSeptet.mapped_support_subset),
   ("lem:zero", ``SparseSeptet.cycle_zero),
   ("lem:zero", ``SparseSeptet.zero_table),
   ("lem:candidate", ``SparseSeptet.candidate_iff),
   ("thm:algorithm", ``SparseSeptet.sparse_omission_exact),
   ("thm:algorithm", ``SparseSeptet.unique_owner),
   ("thm:algorithm", ``SparseSeptet.unique_extension),
   ("thm:algorithm", ``SparseSeptet.candidate_visits_exact),
   ("thm:algorithm", ``SparseSeptet.candidate_count_bound),
   ("thm:algorithm", ``SparseSeptet.evaluation_budget),
   ("thm:algorithm", ``SparseSeptet.total_probe_budget),
   ("thm:algorithm", ``SparseSeptet.owner_probes_per_support),
   ("prop:dense", ``SparseSeptet.constant_table),
   ("prop:dense", ``SparseSeptet.septets_per_support),
   ("prop:dense", ``SparseSeptet.dense_output_count),
   ("prop:dense", ``SparseSeptet.dense_alignment),
   ("prop:star", ``SparseSeptet.cycle_star),
   ("prop:star", ``SparseSeptet.star_formula),
   ("prop:star", ``SparseSeptet.star_positive_iff),
   ("prop:dna", ``SparseSeptet.dna_star_bridge),
   ("prop:dna", ``SparseSeptet.dna_counterexample),
   ("prop:dna", ``SparseSeptet.dna_zero_initial_sextets),
   ("thm:decoder", ``SparseSeptet.finite_min_mem),
   ("thm:decoder", ``SparseSeptet.finite_min_le),
   ("thm:decoder", ``SparseSeptet.right_minimum_le),
   ("thm:decoder", ``SparseSeptet.right_minimum_witness),
   ("thm:decoder", ``SparseSeptet.right_minimum_nonnegative),
   ("thm:decoder", ``SparseSeptet.extension_gap_nonnegative),
   ("thm:decoder", ``SparseSeptet.gap_mem_full),
   ("thm:decoder", ``SparseSeptet.positive_full_gap),
   ("thm:decoder", ``SparseSeptet.positive_certificate_weight),
   ("thm:decoder", ``SparseSeptet.full_split_decoder),
   ("thm:fullcount", ``SparseSeptet.mem_full_certificates),
   ("thm:fullcount", ``SparseSeptet.full_certificate_exists),
   ("thm:fullcount", ``SparseSeptet.full_certificate_count),
   ("thm:fullcount", ``SparseSeptet.positive_balanced_covered),
   ("thm:fullcount", ``SparseSeptet.positive_full_count_sparse),
   ("thm:fullcount", ``SparseSeptet.positive_full_count),
   ("thm:fullcount", ``SparseSeptet.positive_certificate_count),
   ("thm:fullcount", ``SparseSeptet.full_decode_probe_budget),
   ("thm:fullcount", ``SparseSeptet.full_verification_probe_budget),
   ("thm:seeds", ``SparseSeptet.seed_coverage),
   ("thm:seeds", ``SparseSeptet.seed_count),
   ("thm:seeds", ``SparseSeptet.improved_count),
   ("lem:children", ``SparseSeptet.children_cover),
   ("lem:children", ``SparseSeptet.drop_card),
   ("lem:children", ``SparseSeptet.unique_parent),
   ("lem:combine", ``SparseSeptet.restricted_gaps),
   ("lem:combine", ``SparseSeptet.combine_exact),
   ("lem:combine", ``SparseSeptet.nonnegative_gaps),
   ("thm:reconstruction", ``SparseSeptet.local_query),
   ("thm:reconstruction", ``SparseSeptet.reconstruction),
   ("thm:cost", ``SparseSeptet.block_count),
   ("thm:cost", ``SparseSeptet.level_bound),
   ("thm:cost", ``SparseSeptet.work_space)]

elab "#verify_sparseseptet" : command => do
  let env ← getEnv
  let included : List Name := [`SparseSeptet, `SparseSeptet.BlockDefs, `SparseSeptet.Defs, `SparseSeptet.Full, `SparseSeptet.FullDefs, `SparseSeptet.Levels, `SparseSeptet.Main, `SparseSeptet.Reconstruct, `SparseSeptet.Restriction, `SparseSeptet.Seeds, `SparseSeptet.Solution]
  let required : List Name := [`SparseSeptetChallenge.all_sextet_supports_six, `SparseSeptetChallenge.row_keys_valid, `SparseSeptetChallenge.star_keys_valid, `SparseSeptetChallenge.map_key_support, `SparseSeptetChallenge.mapped_support_six, `SparseSeptetChallenge.mapped_support_subset, `SparseSeptetChallenge.cycle_zero, `SparseSeptetChallenge.zero_table, `SparseSeptetChallenge.candidate_iff, `SparseSeptetChallenge.sparse_omission_exact, `SparseSeptetChallenge.unique_owner, `SparseSeptetChallenge.unique_extension, `SparseSeptetChallenge.candidate_visits_exact, `SparseSeptetChallenge.candidate_count_bound, `SparseSeptetChallenge.evaluation_budget, `SparseSeptetChallenge.total_probe_budget, `SparseSeptetChallenge.owner_probes_per_support, `SparseSeptetChallenge.constant_table, `SparseSeptetChallenge.septets_per_support, `SparseSeptetChallenge.dense_output_count, `SparseSeptetChallenge.dense_alignment, `SparseSeptetChallenge.cycle_star, `SparseSeptetChallenge.star_formula, `SparseSeptetChallenge.star_positive_iff, `SparseSeptetChallenge.dna_star_bridge, `SparseSeptetChallenge.dna_counterexample, `SparseSeptetChallenge.dna_zero_initial_sextets, `SparseSeptetChallenge.finite_min_mem, `SparseSeptetChallenge.finite_min_le, `SparseSeptetChallenge.right_minimum_le, `SparseSeptetChallenge.right_minimum_witness, `SparseSeptetChallenge.right_minimum_nonnegative, `SparseSeptetChallenge.extension_gap_nonnegative, `SparseSeptetChallenge.gap_mem_full, `SparseSeptetChallenge.positive_full_gap, `SparseSeptetChallenge.positive_certificate_weight, `SparseSeptetChallenge.full_split_decoder, `SparseSeptetChallenge.mem_full_certificates, `SparseSeptetChallenge.full_certificate_exists, `SparseSeptetChallenge.full_certificate_count, `SparseSeptetChallenge.positive_balanced_covered, `SparseSeptetChallenge.positive_full_count_sparse, `SparseSeptetChallenge.positive_full_count, `SparseSeptetChallenge.positive_certificate_count, `SparseSeptetChallenge.full_decode_probe_budget, `SparseSeptetChallenge.full_verification_probe_budget, `SparseSeptetChallenge.seed_coverage, `SparseSeptetChallenge.seed_count, `SparseSeptetChallenge.improved_count, `SparseSeptetChallenge.children_cover, `SparseSeptetChallenge.drop_card, `SparseSeptetChallenge.unique_parent, `SparseSeptetChallenge.restricted_gaps, `SparseSeptetChallenge.combine_exact, `SparseSeptetChallenge.nonnegative_gaps, `SparseSeptetChallenge.local_query, `SparseSeptetChallenge.reconstruction, `SparseSeptetChallenge.block_count, `SparseSeptetChallenge.level_bound, `SparseSeptetChallenge.work_space]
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

#verify_sparseseptet
