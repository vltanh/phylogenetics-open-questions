module

public meta import Lean.Elab.Command
import all GallConsensus.Amplification
import all GallConsensus.Anchor
import all GallConsensus.Bellman
import all GallConsensus.Charge
import all GallConsensus.Decomposition
import all GallConsensus.Defs
import all GallConsensus.ForestDefs
import all GallConsensus.Joint
import all GallConsensus.Main
import all GallConsensus.Optimal
import all GallConsensus.Outside
import all GallConsensus.Quarnets
import all GallConsensus.SliceDefs
import all GallConsensus.Slices
import all GallConsensus.Solution
import all GallConsensus.Sound
import all GallConsensus.Support
import all GallConsensus.TaxonDefs
import all GallConsensus.WordDefs

/-! Kernel axiom audit. -/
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
  [("thm:restriction", ``GallConsensus.port_deletion_commutes),
   ("thm:restriction", ``GallConsensus.cycle_word_pruning),
   ("thm:restriction", ``GallConsensus.path_word_pruning),
   ("thm:restriction", ``GallConsensus.quartet_types),
   ("thm:restriction", ``GallConsensus.four_port_multiplicity),
   ("thm:dp", ``GallConsensus.cycle_charged_once),
   ("thm:dp", ``GallConsensus.tree_charged_once),
   ("thm:dp", ``GallConsensus.gall_route_eq),
   ("thm:dp", ``GallConsensus.exact_gall_consensus),
   ("thm:dp", ``GallConsensus.state_count),
   ("lem:unfold", ``GallConsensus.repairRank_lt),
   ("lem:unfold", ``GallConsensus.repairRank_injective),
   ("lem:unfold", ``GallConsensus.repair_pair_loss),
   ("lem:scale", ``GallConsensus.rawDistance_eq_fullDistance),
   ("lem:scale", ``GallConsensus.fullScore_expansion),
   ("lem:scale", ``GallConsensus.remainder_le),
   ("lem:scale", ``GallConsensus.residualCap_lt_square),
   ("lem:scale", ``GallConsensus.fullScore_threshold_iff),
   ("thm:hardness", ``GallConsensus.taxon_quartet_reduction),
   ("lem:charge", ``GallConsensus.hybrid_owner),
   ("lem:charge", ``GallConsensus.crossing_owner),
   ("lem:charge", ``GallConsensus.ownership),
   ("lem:charge", ``GallConsensus.unique_view),
   ("lem:charge", ``GallConsensus.local_shape),
   ("lem:charge", ``GallConsensus.decoded_quartet),
   ("thm:exact", ``GallConsensus.move_decreases),
   ("thm:exact", ``GallConsensus.score_take),
   ("thm:exact", ``GallConsensus.attain_piece),
   ("thm:exact", ``GallConsensus.exact_consensus),
   ("thm:exact", ``GallConsensus.joint_consensus),
   ("thm:vote", ``GallConsensus.plurality_recovery),
   ("lem:slice", ``GallConsensus.slice_ranking),
   ("thm:general", ``GallConsensus.slice_threshold),
   ("thm:general", ``GallConsensus.general_threshold),
   ("thm:support", ``GallConsensus.support_cost),
   ("thm:support", ``GallConsensus.conditional_optimum),
   ("thm:support", ``GallConsensus.vote_threshold),
   ("thm:support", ``GallConsensus.outside_iff)]

elab "audit_gall_consensus" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required : List Name := [`GallConsensusChallenge.port_deletion_commutes, `GallConsensusChallenge.cycle_word_pruning, `GallConsensusChallenge.path_word_pruning, `GallConsensusChallenge.quartet_types, `GallConsensusChallenge.four_port_multiplicity, `GallConsensusChallenge.cycle_charged_once, `GallConsensusChallenge.tree_charged_once, `GallConsensusChallenge.gall_route_eq, `GallConsensusChallenge.exact_gall_consensus, `GallConsensusChallenge.state_count, `GallConsensusChallenge.repairRank_lt, `GallConsensusChallenge.repairRank_injective, `GallConsensusChallenge.repair_pair_loss, `GallConsensusChallenge.rawDistance_eq_fullDistance, `GallConsensusChallenge.fullScore_expansion, `GallConsensusChallenge.remainder_le, `GallConsensusChallenge.residualCap_lt_square, `GallConsensusChallenge.fullScore_threshold_iff, `GallConsensusChallenge.taxon_quartet_reduction, `GallConsensusChallenge.hybrid_owner, `GallConsensusChallenge.crossing_owner, `GallConsensusChallenge.ownership, `GallConsensusChallenge.unique_view, `GallConsensusChallenge.local_shape, `GallConsensusChallenge.decoded_quartet, `GallConsensusChallenge.move_decreases, `GallConsensusChallenge.score_take, `GallConsensusChallenge.attain_piece, `GallConsensusChallenge.exact_consensus, `GallConsensusChallenge.joint_consensus, `GallConsensusChallenge.plurality_recovery, `GallConsensusChallenge.slice_ranking, `GallConsensusChallenge.slice_threshold, `GallConsensusChallenge.general_threshold, `GallConsensusChallenge.support_cost, `GallConsensusChallenge.conditional_optimum, `GallConsensusChallenge.vote_threshold, `GallConsensusChallenge.outside_iff]
  let mut checked : NameSet := {}
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`GallConsensus).isPrefixOf m && m != `GallConsensus.Challenge then
      for name in d.constNames do
        let axioms ← liftCoreM <| collectAxioms name
        checked := checked.insert name
        if axioms.any (!standard.contains ·) then
          bad := bad.push name
          logInfo m!"{name}: {axioms}"
  unless bad.isEmpty do
    throwError m!"Non-standard axioms in {bad}"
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
  logInfo m!"Checked {checked.size} declarations and all Solution targets"

audit_gall_consensus
