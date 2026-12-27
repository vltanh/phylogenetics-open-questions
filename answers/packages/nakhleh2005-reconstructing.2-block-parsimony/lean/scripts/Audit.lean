module
public meta import Lean.Elab.Command
import all BlockParsimony
import all BlockParsimony.Assemble
import all BlockParsimony.Bands
import all BlockParsimony.Branch
import all BlockParsimony.Breadth
import all BlockParsimony.Charge
import all BlockParsimony.Collapse
import all BlockParsimony.Columns
import all BlockParsimony.Conflict
import all BlockParsimony.Defs
import all BlockParsimony.Descent
import all BlockParsimony.Difference
import all BlockParsimony.Fibres
import all BlockParsimony.Forest
import all BlockParsimony.Gain
import all BlockParsimony.Goals
import all BlockParsimony.Height
import all BlockParsimony.Main
import all BlockParsimony.Options
import all BlockParsimony.Passage
import all BlockParsimony.Peel
import all BlockParsimony.Regions
import all BlockParsimony.Rounds
import all BlockParsimony.Schedule
import all BlockParsimony.Shift
import all BlockParsimony.Solution
import all BlockParsimony.Stripes
import all BlockParsimony.Structure
import all BlockParsimony.Travel
import all BlockParsimony.Windows
import all BlockParsimony.Zones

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
  [("lem:fibres", ``BlockParsimony.word_transform),
   ("lem:step", ``BlockParsimony.vertex_elimination),
   ("lem:piece", ``BlockParsimony.switch_count),
   ("lem:piece", ``BlockParsimony.piece_evaluation),
   ("thm:block", ``BlockParsimony.word_program),
   ("thm:block", ``BlockParsimony.block_threshold),
   ("thm:layout", ``BlockParsimony.blob_schedule),
   ("thm:merge", ``BlockParsimony.compressed_block),
   ("lem:independent", ``BlockParsimony.independent_blocks),
   ("lem:independent", ``BlockParsimony.split_lower),
   ("lem:ratio", ``BlockParsimony.arbitrary_display),
   ("lem:vote", ``BlockParsimony.merge_choices),
   ("thm:regret", ``BlockParsimony.conflict_certificate),
   ("thm:regret", ``BlockParsimony.conflict_gap),
   ("lem:branch", ``BlockParsimony.branch_minimum),
   ("lem:branch", ``BlockParsimony.conflict_branch),
   ("lem:bypass", ``BlockParsimony.bypass_witness),
   ("lem:bypass", ``BlockParsimony.bypass_optimum),
   ("lem:bypass", ``BlockParsimony.fixed_optimum),
   ("lem:touched", ``BlockParsimony.active_parts),
   ("lem:loss", ``BlockParsimony.disagreement),
   ("lem:average", ``BlockParsimony.mean_charge),
   ("lem:forest", ``BlockParsimony.forest_minimum),
   ("lem:island", ``BlockParsimony.island_minimum),
   ("lem:assemble", ``BlockParsimony.simultaneous_repair),
   ("lem:assemble", ``BlockParsimony.optimal_repair),
   ("lem:terminal", ``BlockParsimony.finite_search),
   ("thm:stable", ``BlockParsimony.approximation),
   ("lem:survey", ``BlockParsimony.survey_exists),
   ("lem:slices", ``BlockParsimony.depth_slice),
   ("thm:cover", ``BlockParsimony.strip_cover),
   ("thm:scheme", ``BlockParsimony.block_scheme),
   ("thm:rounds", ``BlockParsimony.best_shift),
   ("thm:rounds", ``BlockParsimony.weighted_rounds),
   ("thm:menu", ``BlockParsimony.transfer_savings),
   ("lem:budget", ``BlockParsimony.budget_loss),
   ("lem:fibres", ``BlockParsimony.scan_correct),
   ("lem:step", ``BlockParsimony.push_exact),
   ("lem:piece", ``BlockParsimony.piece_choices),
   ("lem:piece", ``BlockParsimony.collapse_exact),
   ("thm:block", ``BlockParsimony.words_exact),
   ("thm:block", ``BlockParsimony.decision),
   ("thm:layout", ``BlockParsimony.Split.scheduled),
   ("thm:merge", ``BlockParsimony.solve_expanded),
   ("lem:independent", ``BlockParsimony.block_optima),
   ("lem:independent", ``BlockParsimony.block_lower),
   ("lem:ratio", ``BlockParsimony.Split.word_ratio),
   ("lem:vote", ``BlockParsimony.cheaper),
   ("thm:regret", ``BlockParsimony.conflict_value),
   ("thm:regret", ``BlockParsimony.conflict_upper),
   ("lem:branch", ``BlockParsimony.force_min),
   ("lem:branch", ``BlockParsimony.choose_branch),
   ("lem:bypass", ``BlockParsimony.SingleExit.words),
   ("lem:bypass", ``BlockParsimony.SingleExit.suppress),
   ("lem:bypass", ``BlockParsimony.opt_decides),
   ("lem:touched", ``BlockParsimony.Normal.touched),
   ("lem:loss", ``BlockParsimony.Normal.word),
   ("lem:average", ``BlockParsimony.Normal.mean),
   ("lem:forest", ``BlockParsimony.forest_exact),
   ("lem:island", ``BlockParsimony.zone_attain),
   ("lem:assemble", ``BlockParsimony.solve_shift),
   ("lem:assemble", ``BlockParsimony.exact_shift),
   ("lem:terminal", ``BlockParsimony.improves),
   ("thm:stable", ``BlockParsimony.approximate),
   ("lem:survey", ``BlockParsimony.Split.survey),
   ("lem:slices", ``BlockParsimony.Binary.slices),
   ("thm:cover", ``BlockParsimony.Binary.partition),
   ("thm:scheme", ``BlockParsimony.scheme),
   ("lem:fibres", ``BlockParsimony.fibre),
   ("lem:fibres", ``BlockParsimony.scan_le),
   ("lem:fibres", ``BlockParsimony.scan_attain),
   ("lem:step", ``BlockParsimony.bill_cons),
   ("lem:step", ``BlockParsimony.bill_update),
   ("lem:step", ``BlockParsimony.bill_add),
   ("lem:step", ``BlockParsimony.push_value),
   ("lem:step", ``BlockParsimony.peel_exact),
   ("lem:piece", ``BlockParsimony.selected),
   ("lem:piece", ``BlockParsimony.peel_agree),
   ("lem:piece", ``BlockParsimony.peel_away),
   ("lem:piece", ``BlockParsimony.pulled),
   ("lem:piece", ``BlockParsimony.pulled_attain),
   ("thm:block", ``BlockParsimony.reduce_exact),
   ("thm:block", ``BlockParsimony.ward),
   ("thm:layout", ``BlockParsimony.Split.schedule),
   ("thm:layout", ``BlockParsimony.Split.piece),
   ("thm:layout", ``BlockParsimony.partial_schedule),
   ("thm:layout", ``BlockParsimony.Net.Ordered.join),
   ("thm:merge", ``BlockParsimony.split_arc),
   ("thm:merge", ``BlockParsimony.split_energy),
   ("thm:merge", ``BlockParsimony.split_bill),
   ("thm:merge", ``BlockParsimony.frequency_sum),
   ("thm:merge", ``BlockParsimony.columns_independent),
   ("thm:merge", ``BlockParsimony.rename_site),
   ("thm:merge", ``BlockParsimony.compressed),
   ("lem:ratio", ``BlockParsimony.Split.compare),
   ("lem:ratio", ``BlockParsimony.Split.ratio),
   ("lem:ratio", ``BlockParsimony.Split.flat),
   ("lem:vote", ``BlockParsimony.pick),
   ("thm:regret", ``BlockParsimony.separate_choice),
   ("thm:regret", ``BlockParsimony.cost_at_vote),
   ("lem:branch", ``BlockParsimony.discord_vertex),
   ("lem:branch", ``BlockParsimony.no_excess),
   ("lem:branch", ``BlockParsimony.force_order),
   ("lem:branch", ``BlockParsimony.force_plan),
   ("lem:branch", ``BlockParsimony.force_count),
   ("lem:branch", ``BlockParsimony.bill_force),
   ("lem:bypass", ``BlockParsimony.SingleExit.short),
   ("lem:bypass", ``BlockParsimony.SingleExit.long),
   ("lem:touched", ``BlockParsimony.Normal.children_pay),
   ("lem:touched", ``BlockParsimony.edge_change),
   ("lem:touched", ``BlockParsimony.Split.total),
   ("lem:touched", ``BlockParsimony.Split.uniform),
   ("lem:loss", ``BlockParsimony.Normal.scalar),
   ("lem:loss", ``BlockParsimony.Normal.balance),
   ("lem:loss", ``BlockParsimony.incidence),
   ("lem:loss", ``BlockParsimony.charge_retics),
   ("lem:loss", ``BlockParsimony.incoming_bound),
   ("lem:average", ``BlockParsimony.Normal.patch_bound),
   ("lem:average", ``BlockParsimony.summed_fee),
   ("lem:average", ``BlockParsimony.arc_triangle),
   ("lem:forest", ``BlockParsimony.forest_bill),
   ("lem:forest", ``BlockParsimony.cheap_forest),
   ("lem:forest", ``BlockParsimony.forest_min),
   ("lem:island", ``BlockParsimony.zone_lower),
   ("lem:island", ``BlockParsimony.forest_words),
   ("lem:island", ``BlockParsimony.encoded_energy),
   ("lem:assemble", ``BlockParsimony.assemble),
   ("lem:assemble", ``BlockParsimony.cell_order),
   ("lem:assemble", ``BlockParsimony.cell_closed),
   ("lem:terminal", ``BlockParsimony.finish),
   ("thm:stable", ``BlockParsimony.Normal.gap),
   ("thm:stable", ``BlockParsimony.rearrange),
   ("thm:stable", ``BlockParsimony.stable_ratio),
   ("lem:survey", ``BlockParsimony.Split.local_prev),
   ("lem:survey", ``BlockParsimony.Split.portal_zero),
   ("lem:survey", ``BlockParsimony.Split.local_edge),
   ("lem:survey", ``BlockParsimony.Split.propagate),
   ("lem:slices", ``BlockParsimony.Split.total_degrees),
   ("lem:slices", ``BlockParsimony.Survey.prefix),
   ("lem:slices", ``BlockParsimony.Binary.partial_degrees),
   ("thm:cover", ``BlockParsimony.colouring),
   ("thm:cover", ``BlockParsimony.ancestor_key),
   ("thm:cover", ``BlockParsimony.boundary_count),
   ("thm:cover", ``BlockParsimony.secure),
   ("thm:cover", ``BlockParsimony.Layers.size),
   ("thm:cover", ``BlockParsimony.Binary.binary_prev),
   ("thm:cover", ``BlockParsimony.Binary.zone_size),
   ("thm:cover", ``BlockParsimony.floor_key)]

elab "#audit_covered" : command => do
  let env ← getEnv
  let included : List Name := [`BlockParsimony, `BlockParsimony.Assemble, `BlockParsimony.Bands, `BlockParsimony.Branch, `BlockParsimony.Breadth, `BlockParsimony.Charge, `BlockParsimony.Collapse, `BlockParsimony.Columns, `BlockParsimony.Conflict, `BlockParsimony.Defs, `BlockParsimony.Descent, `BlockParsimony.Difference, `BlockParsimony.Fibres, `BlockParsimony.Forest, `BlockParsimony.Gain, `BlockParsimony.Goals, `BlockParsimony.Height, `BlockParsimony.Main, `BlockParsimony.Options, `BlockParsimony.Passage, `BlockParsimony.Peel, `BlockParsimony.Regions, `BlockParsimony.Rounds, `BlockParsimony.Schedule, `BlockParsimony.Shift, `BlockParsimony.Solution, `BlockParsimony.Stripes, `BlockParsimony.Structure, `BlockParsimony.Travel, `BlockParsimony.Windows, `BlockParsimony.Zones]
  let required : List Name := [`BlockParsimonyChallenge.word_transform, `BlockParsimonyChallenge.vertex_elimination, `BlockParsimonyChallenge.switch_count, `BlockParsimonyChallenge.piece_evaluation, `BlockParsimonyChallenge.word_program, `BlockParsimonyChallenge.block_threshold, `BlockParsimonyChallenge.blob_schedule, `BlockParsimonyChallenge.compressed_block, `BlockParsimonyChallenge.independent_blocks, `BlockParsimonyChallenge.split_lower, `BlockParsimonyChallenge.arbitrary_display, `BlockParsimonyChallenge.merge_choices, `BlockParsimonyChallenge.conflict_certificate, `BlockParsimonyChallenge.conflict_gap, `BlockParsimonyChallenge.branch_minimum, `BlockParsimonyChallenge.conflict_branch, `BlockParsimonyChallenge.bypass_witness, `BlockParsimonyChallenge.bypass_optimum, `BlockParsimonyChallenge.fixed_optimum, `BlockParsimonyChallenge.active_parts, `BlockParsimonyChallenge.disagreement, `BlockParsimonyChallenge.mean_charge, `BlockParsimonyChallenge.forest_minimum, `BlockParsimonyChallenge.island_minimum, `BlockParsimonyChallenge.simultaneous_repair, `BlockParsimonyChallenge.optimal_repair, `BlockParsimonyChallenge.finite_search, `BlockParsimonyChallenge.approximation, `BlockParsimonyChallenge.survey_exists, `BlockParsimonyChallenge.depth_slice, `BlockParsimonyChallenge.strip_cover, `BlockParsimonyChallenge.block_scheme, `BlockParsimonyChallenge.best_shift, `BlockParsimonyChallenge.weighted_rounds, `BlockParsimonyChallenge.transfer_savings, `BlockParsimonyChallenge.budget_loss]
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

#audit_covered
