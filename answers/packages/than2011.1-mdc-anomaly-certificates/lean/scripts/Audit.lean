module
public meta import Lean.Elab.Command
import all MDCAnomaly
import all MDCAnomaly.Axis
import all MDCAnomaly.BlockMoves
import all MDCAnomaly.Calibration
import all MDCAnomaly.Cells
import all MDCAnomaly.Changes
import all MDCAnomaly.ChangesClade
import all MDCAnomaly.Clades
import all MDCAnomaly.Compress
import all MDCAnomaly.Defs
import all MDCAnomaly.FiveWeights
import all MDCAnomaly.Ideal
import all MDCAnomaly.Linear
import all MDCAnomaly.Main
import all MDCAnomaly.Minimum
import all MDCAnomaly.Optimal
import all MDCAnomaly.Persistence
import all MDCAnomaly.Polynomials
import all MDCAnomaly.Regions
import all MDCAnomaly.Representatives
import all MDCAnomaly.Size
import all MDCAnomaly.Solution
import all MDCAnomaly.Spectrum
import all MDCAnomaly.Stem
import all MDCAnomaly.Substitution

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
  [("lem:compress", ``MDCAnomaly.project_payoff),
   ("lem:compress", ``MDCAnomaly.project_pair),
   ("lem:compress", ``MDCAnomaly.project_paths),
   ("lem:compress", ``MDCAnomaly.project_branch),
   ("lem:compress", ``MDCAnomaly.project_walk),
   ("prop:weights", ``MDCAnomaly.one_clade),
   ("prop:weights", ``MDCAnomaly.walk_linear),
   ("prop:weights", ``MDCAnomaly.singleton_cost),
   ("prop:weights", ``MDCAnomaly.expected_score),
   ("lem:best", ``MDCAnomaly.taxa_nonempty),
   ("lem:best", ``MDCAnomaly.code_taxa),
   ("lem:best", ``MDCAnomaly.cut_iff),
   ("lem:best", ``MDCAnomaly.fork_sizes),
   ("lem:best", ``MDCAnomaly.fork_cut),
   ("lem:best", ``MDCAnomaly.best_lower),
   ("lem:best", ``MDCAnomaly.best_attained),
   ("thm:test", ``MDCAnomaly.tests_iff),
   ("thm:test", ``MDCAnomaly.anomaly_test),
   ("thm:test", ``MDCAnomaly.anomaly_iff),
   ("thm:test", ``MDCAnomaly.optimum_at),
   ("lem:polynomial", ``MDCAnomaly.mass_polynomial),
   ("lem:polynomial", ``MDCAnomaly.walk_polynomial),
   ("lem:polynomial", ``MDCAnomaly.expected_polynomial),
   ("lem:polynomial", ``MDCAnomaly.contrast_polynomial),
   ("thm:cells", ``MDCAnomaly.candidate_iff),
   ("thm:cells", ``MDCAnomaly.sign_cells),
   ("lem:spectrum", ``MDCAnomaly.leaf_count),
   ("lem:spectrum", ``MDCAnomaly.variable_branch),
   ("lem:spectrum", ``MDCAnomaly.single_edge),
   ("lem:spectrum", ``MDCAnomaly.score_spectrum),
   ("thm:cuts", ``MDCAnomaly.edge_crossings),
   ("thm:cuts", ``MDCAnomaly.critical_values),
   ("thm:cuts", ``MDCAnomaly.axis_cells),
   ("cor:cherry", ``MDCAnomaly.cherry_interpolation),
   ("cor:cherry", ``MDCAnomaly.cherry_interval),
   ("prop:gaps", ``MDCAnomaly.five_gap_values),
   ("prop:gaps", ``MDCAnomaly.nni_gaps),
   ("prop:gaps", ``MDCAnomaly.five_local),
   ("lem:screen", ``MDCAnomaly.five_alternatives),
   ("thm:five", ``MDCAnomaly.five_optimum),
   ("thm:five", ``MDCAnomaly.five_uniqueness),
   ("thm:five", ``MDCAnomaly.five_minimum),
   ("thm:five", ``MDCAnomaly.closest_ordered),
   ("thm:five", ``MDCAnomaly.invisible_region),
   ("thm:stem", ``MDCAnomaly.stem_thresholds),
   ("thm:stem", ``MDCAnomaly.inward_cherries),
   ("prop:witness", ``MDCAnomaly.sharp_slice),
   ("prop:witness", ``MDCAnomaly.rational_nni_gaps),
   ("prop:witness", ``MDCAnomaly.witness_scores),
   ("prop:witness", ``MDCAnomaly.witness_nni_agreement),
   ("prop:witness", ``MDCAnomaly.witness_normalized),
   ("prop:witness", ``MDCAnomaly.witness_nonnegative),
   ("prop:witness", ``MDCAnomaly.witness_support),
   ("prop:witness", ``MDCAnomaly.reference_cost),
   ("prop:witness", ``MDCAnomaly.rival_cost),
   ("prop:witness", ``MDCAnomaly.strict_nni_local),
   ("prop:witness", ``MDCAnomaly.quantitative_nni_margin),
   ("prop:witness", ``MDCAnomaly.minimum_nni_margin_attained),
   ("prop:witness", ``MDCAnomaly.nonlocal_improvement),
   ("prop:witness", ``MDCAnomaly.five_taxon_trap),
   ("prop:witness", ``MDCAnomaly.gamma_positive),
   ("prop:witness", ``MDCAnomaly.gamma_below_local_margin),
   ("prop:witness", ``MDCAnomaly.profile_witness),
   ("prop:witness", ``MDCAnomaly.global_witness),
   ("lem:clades", ``MDCAnomaly.mask_bit),
   ("lem:clades", ``MDCAnomaly.fits),
   ("lem:clades", ``MDCAnomaly.pieces_full),
   ("lem:clades", ``MDCAnomaly.pieces_split),
   ("lem:clades", ``MDCAnomaly.pieces_pos),
   ("lem:clades", ``MDCAnomaly.pieces_disjoint),
   ("lem:clades", ``MDCAnomaly.dc_fork),
   ("lem:clades", ``MDCAnomaly.part_taxa),
   ("lem:clades", ``MDCAnomaly.part_pieces),
   ("lem:clades", ``MDCAnomaly.part_cost),
   ("lem:clades", ``MDCAnomaly.crossing_cost),
   ("lem:substitute", ``MDCAnomaly.substitution_membership),
   ("lem:substitute", ``MDCAnomaly.substitution_valid),
   ("lem:substitute", ``MDCAnomaly.substitution_subset),
   ("lem:substitute", ``MDCAnomaly.block_occurs),
   ("lem:substitute", ``MDCAnomaly.substitution_pieces),
   ("lem:substitute", ``MDCAnomaly.substitution_cost),
   ("lem:substitute", ``MDCAnomaly.expanded_taxa),
   ("lem:substitute", ``MDCAnomaly.ideal_score),
   ("prop:move", ``MDCAnomaly.rotation_crosses),
   ("prop:move", ``MDCAnomaly.nni_crosses),
   ("prop:move", ``MDCAnomaly.nni_leaves),
   ("prop:move", ``MDCAnomaly.expanded_move),
   ("prop:move", ``MDCAnomaly.ideal_margins),
   ("lem:bound", ``MDCAnomaly.pieces_bound),
   ("lem:bound", ``MDCAnomaly.cost_bound),
   ("lem:bound", ``MDCAnomaly.bounded_residual),
   ("lem:mixture", ``MDCAnomaly.mixture_margin),
   ("lem:mixture", ``MDCAnomaly.padding_error_identity),
   ("lem:mixture", ``MDCAnomaly.padding_error_budget),
   ("lem:mixture", ``MDCAnomaly.survival_budget),
   ("thm:persistence", ``MDCAnomaly.comb_block),
   ("thm:persistence", ``MDCAnomaly.block_persistence),
   ("thm:persistence", ``MDCAnomaly.every_size)]

elab "#verify_mdcanomaly" : command => do
  let env ← getEnv
  let included : List Name := [`MDCAnomaly,
    `MDCAnomaly.Axis,
    `MDCAnomaly.BlockMoves,
    `MDCAnomaly.Calibration,
    `MDCAnomaly.Cells,
    `MDCAnomaly.Changes,
    `MDCAnomaly.ChangesClade,
    `MDCAnomaly.Clades,
    `MDCAnomaly.Compress,
    `MDCAnomaly.Defs,
    `MDCAnomaly.FiveWeights,
    `MDCAnomaly.Ideal,
    `MDCAnomaly.Linear,
    `MDCAnomaly.Main,
    `MDCAnomaly.Minimum,
    `MDCAnomaly.Optimal,
    `MDCAnomaly.Persistence,
    `MDCAnomaly.Polynomials,
    `MDCAnomaly.Regions,
    `MDCAnomaly.Representatives,
    `MDCAnomaly.Size,
    `MDCAnomaly.Solution,
    `MDCAnomaly.Spectrum,
    `MDCAnomaly.Stem,
    `MDCAnomaly.Substitution]
  let required : List Name := [`MDCAnomalyChallenge.project_payoff,
    `MDCAnomalyChallenge.project_pair,
    `MDCAnomalyChallenge.project_paths,
    `MDCAnomalyChallenge.project_branch,
    `MDCAnomalyChallenge.project_walk,
    `MDCAnomalyChallenge.one_clade,
    `MDCAnomalyChallenge.walk_linear,
    `MDCAnomalyChallenge.singleton_cost,
    `MDCAnomalyChallenge.expected_score,
    `MDCAnomalyChallenge.taxa_nonempty,
    `MDCAnomalyChallenge.code_taxa,
    `MDCAnomalyChallenge.cut_iff,
    `MDCAnomalyChallenge.fork_sizes,
    `MDCAnomalyChallenge.fork_cut,
    `MDCAnomalyChallenge.best_lower,
    `MDCAnomalyChallenge.best_attained,
    `MDCAnomalyChallenge.tests_iff,
    `MDCAnomalyChallenge.anomaly_test,
    `MDCAnomalyChallenge.anomaly_iff,
    `MDCAnomalyChallenge.optimum_at,
    `MDCAnomalyChallenge.mass_polynomial,
    `MDCAnomalyChallenge.walk_polynomial,
    `MDCAnomalyChallenge.expected_polynomial,
    `MDCAnomalyChallenge.contrast_polynomial,
    `MDCAnomalyChallenge.candidate_iff,
    `MDCAnomalyChallenge.sign_cells,
    `MDCAnomalyChallenge.leaf_count,
    `MDCAnomalyChallenge.variable_branch,
    `MDCAnomalyChallenge.single_edge,
    `MDCAnomalyChallenge.score_spectrum,
    `MDCAnomalyChallenge.edge_crossings,
    `MDCAnomalyChallenge.critical_values,
    `MDCAnomalyChallenge.axis_cells,
    `MDCAnomalyChallenge.cherry_interpolation,
    `MDCAnomalyChallenge.cherry_interval,
    `MDCAnomalyChallenge.five_gap_values,
    `MDCAnomalyChallenge.nni_gaps,
    `MDCAnomalyChallenge.five_local,
    `MDCAnomalyChallenge.five_alternatives,
    `MDCAnomalyChallenge.five_optimum,
    `MDCAnomalyChallenge.five_uniqueness,
    `MDCAnomalyChallenge.five_minimum,
    `MDCAnomalyChallenge.closest_ordered,
    `MDCAnomalyChallenge.invisible_region,
    `MDCAnomalyChallenge.stem_thresholds,
    `MDCAnomalyChallenge.inward_cherries,
    `MDCAnomalyChallenge.sharp_slice,
    `MDCAnomalyChallenge.rational_nni_gaps,
    `MDCAnomalyChallenge.witness_scores,
    `MDCAnomalyChallenge.witness_nni_agreement,
    `MDCAnomalyChallenge.witness_normalized,
    `MDCAnomalyChallenge.witness_nonnegative,
    `MDCAnomalyChallenge.witness_support,
    `MDCAnomalyChallenge.reference_cost,
    `MDCAnomalyChallenge.rival_cost,
    `MDCAnomalyChallenge.strict_nni_local,
    `MDCAnomalyChallenge.quantitative_nni_margin,
    `MDCAnomalyChallenge.minimum_nni_margin_attained,
    `MDCAnomalyChallenge.nonlocal_improvement,
    `MDCAnomalyChallenge.five_taxon_trap,
    `MDCAnomalyChallenge.gamma_positive,
    `MDCAnomalyChallenge.gamma_below_local_margin,
    `MDCAnomalyChallenge.profile_witness,
    `MDCAnomalyChallenge.global_witness,
    `MDCAnomalyChallenge.mask_bit,
    `MDCAnomalyChallenge.fits,
    `MDCAnomalyChallenge.pieces_full,
    `MDCAnomalyChallenge.pieces_split,
    `MDCAnomalyChallenge.pieces_pos,
    `MDCAnomalyChallenge.pieces_disjoint,
    `MDCAnomalyChallenge.dc_fork,
    `MDCAnomalyChallenge.part_taxa,
    `MDCAnomalyChallenge.part_pieces,
    `MDCAnomalyChallenge.part_cost,
    `MDCAnomalyChallenge.crossing_cost,
    `MDCAnomalyChallenge.substitution_membership,
    `MDCAnomalyChallenge.substitution_valid,
    `MDCAnomalyChallenge.substitution_subset,
    `MDCAnomalyChallenge.block_occurs,
    `MDCAnomalyChallenge.substitution_pieces,
    `MDCAnomalyChallenge.substitution_cost,
    `MDCAnomalyChallenge.expanded_taxa,
    `MDCAnomalyChallenge.ideal_score,
    `MDCAnomalyChallenge.rotation_crosses,
    `MDCAnomalyChallenge.nni_crosses,
    `MDCAnomalyChallenge.nni_leaves,
    `MDCAnomalyChallenge.expanded_move,
    `MDCAnomalyChallenge.ideal_margins,
    `MDCAnomalyChallenge.pieces_bound,
    `MDCAnomalyChallenge.cost_bound,
    `MDCAnomalyChallenge.bounded_residual,
    `MDCAnomalyChallenge.mixture_margin,
    `MDCAnomalyChallenge.padding_error_identity,
    `MDCAnomalyChallenge.padding_error_budget,
    `MDCAnomalyChallenge.survival_budget,
    `MDCAnomalyChallenge.comb_block,
    `MDCAnomalyChallenge.block_persistence,
    `MDCAnomalyChallenge.every_size]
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

#verify_mdcanomaly
