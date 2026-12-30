module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all TripletStar
import all TripletStar.Certificate
import all TripletStar.Contractions
import all TripletStar.Criterion
import all TripletStar.Defs
import all TripletStar.Display
import all TripletStar.FiveCertificate
import all TripletStar.FiveDefs
import all TripletStar.Main
import all TripletStar.Packing
import all TripletStar.ProfileDefs
import all TripletStar.Profiles
import all TripletStar.Replication
import all TripletStar.Small
import all TripletStar.Tied
import all TripletStar.TiedDefs
import all TripletStar.Topology
import all TripletStar.Weighted
import all TripletStar.WeightedBound
import all TripletStar.WeightedCertificate
import all TripletStar.WeightedDefs
import all TripletStar.Witness
import all TripletStar.Solution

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
  [("lem:display", ``TripletStar.own_clade),
   ("lem:display", ``TripletStar.has_union),
   ("lem:display", ``TripletStar.retained_implies_display),
   ("lem:display", ``TripletStar.separates_nontrivial),
   ("lem:display", ``TripletStar.retained_congr),
   ("lem:display", ``TripletStar.event_unique),
   ("lem:display", ``TripletStar.display_iff),
   ("lem:display", ``TripletStar.binary_value),
   ("lem:display", ``TripletStar.full_upper),
   ("lem:display", ``TripletStar.cluster_value),
   ("lem:display", ``TripletStar.binary_optimal),
   ("lem:display", ``TripletStar.allStar_binary),
   ("lem:display", ``TripletStar.supported_if_voter),
   ("lem:display", ``TripletStar.clades_laminar),
   ("lem:score", ``TripletStar.support_append),
   ("lem:score", ``TripletStar.profileScore_append),
   ("lem:score", ``TripletStar.value_append),
   ("lem:score", ``TripletStar.value_copies),
   ("lem:score", ``TripletStar.total_exact),
   ("lem:gap", ``TripletStar.gap_radius),
   ("thm:pair", ``TripletStar.pair_bound),
   ("lem:pack", ``TripletStar.pack_count),
   ("lem:pack", ``TripletStar.agreement_eq),
   ("lem:cover", ``TripletStar.cover_split),
   ("lem:cover", ``TripletStar.cover_read),
   ("lem:cover", ``TripletStar.covered),
   ("lem:cover", ``TripletStar.read_resolution),
   ("lem:tail", ``TripletStar.tail_bound),
   ("lem:tests", ``TripletStar.five_check),
   ("lem:tests", ``TripletStar.small_check),
   ("thm:small", ``TripletStar.five_bound),
   ("thm:small", ``TripletStar.small_profile),
   ("thm:small", ``TripletStar.small_optimal_input),
   ("prop:tie", ``TripletStar.tied_example),
   ("lem:inputs", ``TripletStar.panel_facts),
   ("lem:inputs", ``TripletStar.center_full),
   ("lem:inputs", ``TripletStar.center_value),
   ("lem:inputs", ``TripletStar.input_values),
   ("lem:inputs", ``TripletStar.copies_facts),
   ("lem:inputs", ``TripletStar.best_voter),
   ("lem:budget", ``TripletStar.panel_splits),
   ("lem:budget", ``TripletStar.panel_budgets),
   ("lem:budget", ``TripletStar.panel_split_gap),
   ("lem:budget", ``TripletStar.block_facts),
   ("lem:budget", ``TripletStar.center_clades),
   ("lem:budget", ``TripletStar.center_losses),
   ("thm:bound", ``TripletStar.panel_bound),
   ("thm:bound", ``TripletStar.panel_value_bound),
   ("thm:bound", ``TripletStar.panel_near),
   ("thm:bound", ``TripletStar.panel_forced),
   ("thm:bound", ``TripletStar.panel_gap),
   ("lem:dominance", ``TripletStar.coefficient_bound),
   ("lem:dominance", ``TripletStar.other_bound),
   ("thm:weighted", ``TripletStar.weighted_maximum),
   ("thm:weighted", ``TripletStar.voter_optimal),
   ("thm:weighted", ``TripletStar.center_optimal),
   ("thm:weighted", ``TripletStar.weighted_unique),
   ("thm:weighted", ``TripletStar.weighted_stability),
   ("thm:criterion", ``TripletStar.weighted_star),
   ("thm:criterion", ``TripletStar.weighted_binary_star),
   ("thm:criterion", ``TripletStar.active_weights),
   ("thm:criterion", ``TripletStar.all_failures),
   ("cor:panel", ``TripletStar.panel_example),
   ("thm:triangle", ``TripletStar.triangle),
   ("thm:triangle", ``TripletStar.balanced),
   ("thm:triangle", ``TripletStar.panel_sizes),
   ("thm:sizes", ``TripletStar.block_forces),
   ("thm:sizes", ``TripletStar.append_forces),
   ("thm:sizes", ``TripletStar.force_consequences),
   ("thm:sizes", ``TripletStar.every_size),
   ("lem:profile", ``TripletStar.profile_facts),
   ("lem:profile", ``TripletStar.weights_correct),
   ("lem:profile", ``TripletStar.fitScore_eq_score),
   ("lem:profile", ``TripletStar.sum_raw),
   ("lem:profile", ``TripletStar.score_le_rawScore),
   ("lem:profile", ``TripletStar.fitScore_le_rawScore),
   ("lem:profile", ``TripletStar.inputs_valid),
   ("lem:profile", ``TripletStar.witness_valid),
   ("lem:profile", ``TripletStar.witness_score),
   ("lem:profile", ``TripletStar.unsupported_triplet),
   ("lem:profile", ``TripletStar.witness_displays_unsupported),
   ("lem:profile", ``TripletStar.input_triple_counts),
   ("lem:profile", ``TripletStar.input_scores),
   ("lem:profile", ``TripletStar.retained_inputs_faithful),
   ("lem:profile", ``TripletStar.retained_profile_identity),
   ("lem:profile", ``TripletStar.exact_fit),
   ("lem:certificate", ``TripletStar.split_certificate),
   ("lem:certificate", ``TripletStar.avoiding_certificate),
   ("lem:certificate", ``TripletStar.upper_full),
   ("lem:certificate", ``TripletStar.avoiding_full),
   ("lem:induction", ``TripletStar.rawScore_le_upper),
   ("lem:induction", ``TripletStar.rawScore_le_avoiding),
   ("lem:induction", ``TripletStar.avoiding_score_le_39),
   ("thm:binary", ``TripletStar.fitScore_le_40),
   ("thm:binary", ``TripletStar.optimizer_forced_clades),
   ("thm:binary", ``TripletStar.common_optimal_clade),
   ("thm:binary", ``TripletStar.strict_consensus_counterexample),
   ("thm:binary", ``TripletStar.witness_clades),
   ("thm:binary", ``TripletStar.optimizer_unique_topology),
   ("lem:loss", ``TripletStar.proper_contractions_lose),
   ("lem:loss", ``TripletStar.distinguishing_triples),
   ("lem:loss", ``TripletStar.witness_losses),
   ("thm:retained", ``TripletStar.retainedScore_le_base),
   ("thm:retained", ``TripletStar.retained_upper),
   ("thm:retained", ``TripletStar.retainedScore_congr),
   ("thm:retained", ``TripletStar.retained_witness_score),
   ("thm:retained", ``TripletStar.retained_witness_attainment),
   ("thm:retained", ``TripletStar.retained_optimizer_forced),
   ("thm:retained", ``TripletStar.retained_strict_consensus_counterexample),
   ("thm:retained", ``TripletStar.full_witness),
   ("thm:repeat", ``TripletStar.repeatedProfile_succ),
   ("thm:repeat", ``TripletStar.repeated_score),
   ("thm:repeat", ``TripletStar.repeated_maximum),
   ("thm:repeat", ``TripletStar.repeated_forced_clade),
   ("thm:repeat", ``TripletStar.repeated_strict_failure),
   ("thm:repeat", ``TripletStar.perturbation_robustness),
   ("thm:repeat", ``TripletStar.retained_repeated_score),
   ("thm:repeat", ``TripletStar.retained_repeated_maximum),
   ("thm:repeat", ``TripletStar.retained_repeated_forced),
   ("thm:repeat", ``TripletStar.retained_perturbation_robustness),
   ("thm:repeat", ``TripletStar.witness_gap),
   ("thm:repeat", ``TripletStar.witness_stability),
   ("thm:repeat", ``TripletStar.witness_repeated)]

elab "#verify_tripletstar" : command => do
  let env ← getEnv
  let included : List Name := [`TripletStar,
    `TripletStar.Certificate,
    `TripletStar.Contractions,
    `TripletStar.Criterion,
    `TripletStar.Defs,
    `TripletStar.Display,
    `TripletStar.FiveCertificate,
    `TripletStar.FiveDefs,
    `TripletStar.Main,
    `TripletStar.Packing,
    `TripletStar.ProfileDefs,
    `TripletStar.Profiles,
    `TripletStar.Replication,
    `TripletStar.Small,
    `TripletStar.Tied,
    `TripletStar.TiedDefs,
    `TripletStar.Topology,
    `TripletStar.Weighted,
    `TripletStar.WeightedBound,
    `TripletStar.WeightedCertificate,
    `TripletStar.WeightedDefs,
    `TripletStar.Witness,
    `TripletStar.Solution]
  let required : List Name := [`TripletStarChallenge.own_clade,
    `TripletStarChallenge.has_union,
    `TripletStarChallenge.retained_implies_display,
    `TripletStarChallenge.separates_nontrivial,
    `TripletStarChallenge.retained_congr,
    `TripletStarChallenge.event_unique,
    `TripletStarChallenge.display_iff,
    `TripletStarChallenge.binary_value,
    `TripletStarChallenge.full_upper,
    `TripletStarChallenge.cluster_value,
    `TripletStarChallenge.binary_optimal,
    `TripletStarChallenge.allStar_binary,
    `TripletStarChallenge.supported_if_voter,
    `TripletStarChallenge.clades_laminar,
    `TripletStarChallenge.support_append,
    `TripletStarChallenge.profileScore_append,
    `TripletStarChallenge.value_append,
    `TripletStarChallenge.value_copies,
    `TripletStarChallenge.total_exact,
    `TripletStarChallenge.gap_radius,
    `TripletStarChallenge.pair_bound,
    `TripletStarChallenge.pack_count,
    `TripletStarChallenge.agreement_eq,
    `TripletStarChallenge.cover_split,
    `TripletStarChallenge.cover_read,
    `TripletStarChallenge.covered,
    `TripletStarChallenge.read_resolution,
    `TripletStarChallenge.tail_bound,
    `TripletStarChallenge.five_check,
    `TripletStarChallenge.small_check,
    `TripletStarChallenge.five_bound,
    `TripletStarChallenge.small_profile,
    `TripletStarChallenge.small_optimal_input,
    `TripletStarChallenge.tied_example,
    `TripletStarChallenge.panel_facts,
    `TripletStarChallenge.center_full,
    `TripletStarChallenge.center_value,
    `TripletStarChallenge.input_values,
    `TripletStarChallenge.copies_facts,
    `TripletStarChallenge.best_voter,
    `TripletStarChallenge.panel_splits,
    `TripletStarChallenge.panel_budgets,
    `TripletStarChallenge.panel_split_gap,
    `TripletStarChallenge.block_facts,
    `TripletStarChallenge.center_clades,
    `TripletStarChallenge.center_losses,
    `TripletStarChallenge.panel_bound,
    `TripletStarChallenge.panel_value_bound,
    `TripletStarChallenge.panel_near,
    `TripletStarChallenge.panel_forced,
    `TripletStarChallenge.panel_gap,
    `TripletStarChallenge.coefficient_bound,
    `TripletStarChallenge.other_bound,
    `TripletStarChallenge.weighted_maximum,
    `TripletStarChallenge.voter_optimal,
    `TripletStarChallenge.center_optimal,
    `TripletStarChallenge.weighted_unique,
    `TripletStarChallenge.weighted_stability,
    `TripletStarChallenge.weighted_star,
    `TripletStarChallenge.weighted_binary_star,
    `TripletStarChallenge.active_weights,
    `TripletStarChallenge.all_failures,
    `TripletStarChallenge.panel_example,
    `TripletStarChallenge.triangle,
    `TripletStarChallenge.balanced,
    `TripletStarChallenge.panel_sizes,
    `TripletStarChallenge.block_forces,
    `TripletStarChallenge.append_forces,
    `TripletStarChallenge.force_consequences,
    `TripletStarChallenge.every_size,
    `TripletStarChallenge.profile_facts,
    `TripletStarChallenge.weights_correct,
    `TripletStarChallenge.fitScore_eq_score,
    `TripletStarChallenge.sum_raw,
    `TripletStarChallenge.score_le_rawScore,
    `TripletStarChallenge.fitScore_le_rawScore,
    `TripletStarChallenge.inputs_valid,
    `TripletStarChallenge.witness_valid,
    `TripletStarChallenge.attainment,
    `TripletStarChallenge.unsupported_triplet,
    `TripletStarChallenge.witness_displays_unsupported,
    `TripletStarChallenge.input_triple_counts,
    `TripletStarChallenge.input_scores,
    `TripletStarChallenge.retained_inputs_faithful,
    `TripletStarChallenge.retained_profile_identity,
    `TripletStarChallenge.exact_fit,
    `TripletStarChallenge.split_certificate,
    `TripletStarChallenge.avoiding_certificate,
    `TripletStarChallenge.upper_full,
    `TripletStarChallenge.avoiding_full,
    `TripletStarChallenge.rawScore_le_upper,
    `TripletStarChallenge.rawScore_le_avoiding,
    `TripletStarChallenge.avoiding_score_le_39,
    `TripletStarChallenge.maximum,
    `TripletStarChallenge.forced_clades,
    `TripletStarChallenge.common_optimal_clade,
    `TripletStarChallenge.strict_failure,
    `TripletStarChallenge.witness_clades,
    `TripletStarChallenge.unique_topology,
    `TripletStarChallenge.contractions,
    `TripletStarChallenge.distinguishing_triples,
    `TripletStarChallenge.witness_losses,
    `TripletStarChallenge.retainedScore_le_base,
    `TripletStarChallenge.retained_maximum,
    `TripletStarChallenge.retainedScore_congr,
    `TripletStarChallenge.retained_witness_score,
    `TripletStarChallenge.retained_attainment,
    `TripletStarChallenge.retained_forced,
    `TripletStarChallenge.retained_failure,
    `TripletStarChallenge.full_witness,
    `TripletStarChallenge.repeatedProfile_succ,
    `TripletStarChallenge.replication,
    `TripletStarChallenge.repeated_max,
    `TripletStarChallenge.repeated_forced_clade,
    `TripletStarChallenge.repeated_failure,
    `TripletStarChallenge.robustness,
    `TripletStarChallenge.retained_replication,
    `TripletStarChallenge.retained_repeated_max,
    `TripletStarChallenge.retained_repeated_forced,
    `TripletStarChallenge.retained_robustness,
    `TripletStarChallenge.witness_gap,
    `TripletStarChallenge.witness_stability,
    `TripletStarChallenge.witness_repeated]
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

#verify_tripletstar
