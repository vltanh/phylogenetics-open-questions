module
public meta import Lean.Elab.Command
import all GreedyTrace
import all GreedyTrace.Alignments
import all GreedyTrace.Base
import all GreedyTrace.ClosedForm
import all GreedyTrace.Continuation
import all GreedyTrace.Cuts
import all GreedyTrace.Defs
import all GreedyTrace.Ends
import all GreedyTrace.Evaluation
import all GreedyTrace.Main
import all GreedyTrace.Numeric
import all GreedyTrace.Partition
import all GreedyTrace.Prefix
import all GreedyTrace.Solution
import all GreedyTrace.Termination
import all GreedyTrace.Threshold
import all GreedyTrace.Variants
import all GreedyTrace.Witness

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
  [("prop:instance", ``GreedyTrace.bounded_matching_weights),
   ("prop:instance", ``GreedyTrace.interval_balanced),
   ("prop:instance", ``GreedyTrace.frontier_centre),
   ("prop:termination", ``GreedyTrace.greedy_exists),
   ("prop:termination", ``GreedyTrace.initial_greedy_exists),
   ("lem:rectangle", ``GreedyTrace.rectangle_cut_bound),
   ("lem:rectangle", ``GreedyTrace.no_y_cut_bound),
   ("lem:prefix", ``GreedyTrace.unique_minimum),
   ("lem:prefix", ``GreedyTrace.minimum_iff_singleton),
   ("lem:prefix", ``GreedyTrace.suffix_minimum),
   ("prop:budget", ``GreedyTrace.run_le_budget),
   ("prop:budget", ``GreedyTrace.small_tail_bound),
   ("prop:budget", ``GreedyTrace.controlled_bound),
   ("prop:budget", ``GreedyTrace.clique_alignment_lower),
   ("thm:robust", ``GreedyTrace.quantitative_obstruction),
   ("thm:robust", ``GreedyTrace.ratio_certificate),
   ("thm:robust", ``GreedyTrace.no_constant_factor),
   ("lem:threshold", ``GreedyTrace.mismatch_bound),
   ("lem:threshold", ``GreedyTrace.loss_lower),
   ("lem:threshold", ``GreedyTrace.suffix_threshold),
   ("lem:five", ``GreedyTrace.five_cost),
   ("lem:five", ``GreedyTrace.five_minimum),
   ("prop:ends", ``GreedyTrace.end_threshold),
   ("prop:ends", ``GreedyTrace.end_split),
   ("prop:ends", ``GreedyTrace.last_whole),
   ("prop:ends", ``GreedyTrace.greedy_to_ends),
   ("thm:exact", ``GreedyTrace.split_value),
   ("thm:exact", ``GreedyTrace.endpoints_score),
   ("thm:exact", ``GreedyTrace.exact_greedy),
   ("thm:exact", ``GreedyTrace.witness_score),
   ("lem:partition", ``GreedyTrace.partition_bound),
   ("lem:partition", ``GreedyTrace.run_optimum_bound),
   ("lem:closed", ``GreedyTrace.best_suffix),
   ("thm:tail", ``GreedyTrace.exact_continuation),
   ("thm:opt", ``GreedyTrace.alignment_bound),
   ("thm:opt", ``GreedyTrace.alignment_optimum),
   ("cor:gap", ``GreedyTrace.no_endpoint_factor)]

elab "#verify_greedytrace" : command => do
  let env ← getEnv
  let included : List Name := [`GreedyTrace,
    `GreedyTrace.Alignments,
    `GreedyTrace.Base,
    `GreedyTrace.ClosedForm,
    `GreedyTrace.Continuation,
    `GreedyTrace.Cuts,
    `GreedyTrace.Defs,
    `GreedyTrace.Ends,
    `GreedyTrace.Evaluation,
    `GreedyTrace.Main,
    `GreedyTrace.Numeric,
    `GreedyTrace.Partition,
    `GreedyTrace.Prefix,
    `GreedyTrace.Solution,
    `GreedyTrace.Termination,
    `GreedyTrace.Threshold,
    `GreedyTrace.Variants,
    `GreedyTrace.Witness]
  let required : List Name := [`GreedyTraceClaims.bounded_matching_weights,
    `GreedyTraceClaims.interval_balanced,
    `GreedyTraceClaims.frontier_centre,
    `GreedyTraceClaims.greedy_exists,
    `GreedyTraceClaims.initial_greedy_exists,
    `GreedyTraceClaims.rectangle_cut_bound,
    `GreedyTraceClaims.no_y_cut_bound,
    `GreedyTraceClaims.unique_minimum,
    `GreedyTraceClaims.minimum_iff_singleton,
    `GreedyTraceClaims.suffix_minimum,
    `GreedyTraceClaims.run_le_budget,
    `GreedyTraceClaims.small_tail_bound,
    `GreedyTraceClaims.controlled_bound,
    `GreedyTraceClaims.clique_alignment_lower,
    `GreedyTraceClaims.quantitative_obstruction,
    `GreedyTraceClaims.ratio_certificate,
    `GreedyTraceClaims.no_constant_factor,
    `GreedyTraceClaims.mismatch_bound,
    `GreedyTraceClaims.loss_lower,
    `GreedyTraceClaims.suffix_threshold,
    `GreedyTraceClaims.five_cost,
    `GreedyTraceClaims.five_minimum,
    `GreedyTraceClaims.end_threshold,
    `GreedyTraceClaims.end_split,
    `GreedyTraceClaims.last_whole,
    `GreedyTraceClaims.greedy_to_ends,
    `GreedyTraceClaims.split_value,
    `GreedyTraceClaims.endpoints_score,
    `GreedyTraceClaims.exact_greedy,
    `GreedyTraceClaims.witness_score,
    `GreedyTraceClaims.partition_bound,
    `GreedyTraceClaims.run_optimum_bound,
    `GreedyTraceClaims.best_suffix,
    `GreedyTraceClaims.exact_continuation,
    `GreedyTraceClaims.alignment_bound,
    `GreedyTraceClaims.alignment_optimum,
    `GreedyTraceClaims.no_endpoint_factor]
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

#verify_greedytrace
