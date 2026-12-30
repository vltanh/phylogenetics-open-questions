module
public meta import Lean.Elab.Command
import all ConfidenceQDS
import all ConfidenceQDS.Attachment
import all ConfidenceQDS.Defs
import all ConfidenceQDS.Gadget
import all ConfidenceQDS.Main
import all ConfidenceQDS.NeighborJoining
import all ConfidenceQDS.Placements
import all ConfidenceQDS.Recovery
import all ConfidenceQDS.Rigidity
import all ConfidenceQDS.Scoring
import all ConfidenceQDS.Sharp
import all ConfidenceQDS.Solution
import all ConfidenceQDS.Threshold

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
  [("lem:placements", ``ConfidenceQDS.five_leaf_coverage),
   ("lem:placements", ``ConfidenceQDS.five_leaf_realization),
   ("lem:placements", ``ConfidenceQDS.target_after_deletion),
   ("lem:placements", ``ConfidenceQDS.partner_after_deletion),
   ("lem:placements", ``ConfidenceQDS.partner_distinct),
   ("lem:placements", ``ConfidenceQDS.neighborhood_from_cherries),
   ("lem:score", ``ConfidenceQDS.loss_by_slot),
   ("lem:score", ``ConfidenceQDS.score_le_loss),
   ("lem:score", ``ConfidenceQDS.score_attained),
   ("lem:score", ``ConfidenceQDS.minimum_exists),
   ("lem:group", ``ConfidenceQDS.placement_difference),
   ("lem:group", ``ConfidenceQDS.single_difference),
   ("lem:group", ``ConfidenceQDS.floor_attained),
   ("lem:group", ``ConfidenceQDS.group_nonneg),
   ("lem:group", ``ConfidenceQDS.group_difference),
   ("thm:threshold", ``ConfidenceQDS.budget_implies_unique),
   ("thm:threshold", ``ConfidenceQDS.split_witness),
   ("thm:threshold", ``ConfidenceQDS.exact_budget_criterion),
   ("cor:half", ``ConfidenceQDS.half_mass),
   ("cor:half", ``ConfidenceQDS.unit_mass),
   ("thm:recovery", ``ConfidenceQDS.decode_budget),
   ("thm:recovery", ``ConfidenceQDS.restrict_loss),
   ("thm:recovery", ``ConfidenceQDS.matrix_recovery),
   ("thm:recovery", ``ConfidenceQDS.unweighted_recovery),
   ("thm:recovery", ``ConfidenceQDS.tree_recovery),
   ("thm:cert", ``ConfidenceQDS.certificate),
   ("thm:cert", ``ConfidenceQDS.strict_certificate),
   ("thm:sharp", ``ConfidenceQDS.reversed_injective),
   ("thm:sharp", ``ConfidenceQDS.ordered_pairings),
   ("thm:sharp", ``ConfidenceQDS.reversed_difference),
   ("thm:sharp", ``ConfidenceQDS.end_count),
   ("thm:sharp", ``ConfidenceQDS.midpoint_table),
   ("lem:switch", ``ConfidenceQDS.rankOne_injective),
   ("lem:switch", ``ConfidenceQDS.rankTwo_injective),
   ("lem:switch", ``ConfidenceQDS.rankOne_first),
   ("lem:switch", ``ConfidenceQDS.rankTwo_first),
   ("lem:switch", ``ConfidenceQDS.local_defect_identity),
   ("lem:switch", ``ConfidenceQDS.local_exchange),
   ("lem:switch", ``ConfidenceQDS.local_witness),
   ("thm:rigidity", ``ConfidenceQDS.exchange_connects),
   ("thm:rigidity", ``ConfidenceQDS.exchange_from_five),
   ("thm:rigidity", ``ConfidenceQDS.universal_rigidity),
   ("thm:rigidity", ``ConfidenceQDS.uniform_iff_switches),
   ("thm:rigidity", ``ConfidenceQDS.nonuniform_has_caterpillar_witness),
   ("cor:pendant", ``ConfidenceQDS.pendant_corrections_cancel),
   ("thm:nj", ``ConfidenceQDS.nj_table),
   ("thm:nj", ``ConfidenceQDS.nj_minimum_below),
   ("thm:nj", ``ConfidenceQDS.nj_minimum_tie),
   ("thm:nj", ``ConfidenceQDS.nj_minimum_above),
   ("thm:nj", ``ConfidenceQDS.wrong_pairs_are_noncherries),
   ("cor:normalized", ``ConfidenceQDS.example_weights_positive),
   ("cor:normalized", ``ConfidenceQDS.normalized_weights_valid),
   ("cor:normalized", ``ConfidenceQDS.normalized_criterion_formula),
   ("cor:normalized", ``ConfidenceQDS.normalized_minimum_iff),
   ("cor:normalized", ``ConfidenceQDS.normalized_wrong_first_merge)]

elab "#verify_confidenceqds" : command => do
  let env ← getEnv
  let included : List Name := [`ConfidenceQDS,
    `ConfidenceQDS.Attachment,
    `ConfidenceQDS.Defs,
    `ConfidenceQDS.Gadget,
    `ConfidenceQDS.Main,
    `ConfidenceQDS.NeighborJoining,
    `ConfidenceQDS.Placements,
    `ConfidenceQDS.Recovery,
    `ConfidenceQDS.Rigidity,
    `ConfidenceQDS.Scoring,
    `ConfidenceQDS.Sharp,
    `ConfidenceQDS.Solution,
    `ConfidenceQDS.Threshold]
  let required : List Name := [`ConfidenceQDSChallenge.five_leaf_coverage,
    `ConfidenceQDSChallenge.five_leaf_realization,
    `ConfidenceQDSChallenge.target_after_deletion,
    `ConfidenceQDSChallenge.partner_after_deletion,
    `ConfidenceQDSChallenge.partner_distinct,
    `ConfidenceQDSChallenge.neighborhood_from_cherries,
    `ConfidenceQDSChallenge.loss_by_slot,
    `ConfidenceQDSChallenge.score_le_loss,
    `ConfidenceQDSChallenge.score_attained,
    `ConfidenceQDSChallenge.minimum_exists,
    `ConfidenceQDSChallenge.placement_difference,
    `ConfidenceQDSChallenge.single_difference,
    `ConfidenceQDSChallenge.floor_attained,
    `ConfidenceQDSChallenge.group_nonneg,
    `ConfidenceQDSChallenge.group_difference,
    `ConfidenceQDSChallenge.budget_implies_unique,
    `ConfidenceQDSChallenge.split_witness,
    `ConfidenceQDSChallenge.exact_budget_criterion,
    `ConfidenceQDSChallenge.half_mass,
    `ConfidenceQDSChallenge.unit_mass,
    `ConfidenceQDSChallenge.decode_budget,
    `ConfidenceQDSChallenge.restrict_loss,
    `ConfidenceQDSChallenge.matrix_recovery,
    `ConfidenceQDSChallenge.unweighted_recovery,
    `ConfidenceQDSChallenge.tree_recovery,
    `ConfidenceQDSChallenge.certificate,
    `ConfidenceQDSChallenge.strict_certificate,
    `ConfidenceQDSChallenge.reversed_injective,
    `ConfidenceQDSChallenge.ordered_pairings,
    `ConfidenceQDSChallenge.reversed_difference,
    `ConfidenceQDSChallenge.end_count,
    `ConfidenceQDSChallenge.midpoint_table,
    `ConfidenceQDSChallenge.rankOne_injective,
    `ConfidenceQDSChallenge.rankTwo_injective,
    `ConfidenceQDSChallenge.rankOne_first,
    `ConfidenceQDSChallenge.rankTwo_first,
    `ConfidenceQDSChallenge.local_defect_identity,
    `ConfidenceQDSChallenge.local_exchange,
    `ConfidenceQDSChallenge.local_witness,
    `ConfidenceQDSChallenge.exchange_connects,
    `ConfidenceQDSChallenge.exchange_from_five,
    `ConfidenceQDSChallenge.universal_rigidity,
    `ConfidenceQDSChallenge.uniform_iff_switches,
    `ConfidenceQDSChallenge.nonuniform_has_caterpillar_witness,
    `ConfidenceQDSChallenge.pendant_corrections_cancel,
    `ConfidenceQDSChallenge.nj_table,
    `ConfidenceQDSChallenge.nj_minimum_below,
    `ConfidenceQDSChallenge.nj_minimum_tie,
    `ConfidenceQDSChallenge.nj_minimum_above,
    `ConfidenceQDSChallenge.wrong_pairs_are_noncherries,
    `ConfidenceQDSChallenge.example_weights_positive,
    `ConfidenceQDSChallenge.normalized_weights_valid,
    `ConfidenceQDSChallenge.normalized_criterion_formula,
    `ConfidenceQDSChallenge.normalized_minimum_iff,
    `ConfidenceQDSChallenge.normalized_wrong_first_merge]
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

#verify_confidenceqds
