module
public meta import Lean.Elab.Command
import all TwoCycleChains
import all TwoCycleChains.Absorb
import all TwoCycleChains.Ambiguity
import all TwoCycleChains.ArbitraryCount
import all TwoCycleChains.BlockDefs
import all TwoCycleChains.Boundary
import all TwoCycleChains.Context
import all TwoCycleChains.ContextDefs
import all TwoCycleChains.Defs
import all TwoCycleChains.Image
import all TwoCycleChains.Main
import all TwoCycleChains.Mimic
import all TwoCycleChains.MimicDefs
import all TwoCycleChains.MimicWindow
import all TwoCycleChains.Ordinary
import all TwoCycleChains.Probes
import all TwoCycleChains.Rank
import all TwoCycleChains.Regular
import all TwoCycleChains.Response
import all TwoCycleChains.ResponseDefs
import all TwoCycleChains.Solution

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
  [("lem:routing", ``TwoCycleChains.cycle_reduction),
   ("lem:routing", ``TwoCycleChains.cycle_nonnegative),
   ("lem:routing", ``TwoCycleChains.cycle_row_sum),
   ("lem:routing", ``TwoCycleChains.survive2_strict),
   ("thm:compression", ``TwoCycleChains.kernel_multiplication),
   ("thm:compression", ``TwoCycleChains.chain_formula),
   ("thm:compression", ``TwoCycleChains.chain_permutation),
   ("thm:compression", ``TwoCycleChains.kernel_coordinates),
   ("cor:context", ``TwoCycleChains.contextual_equivalence),
   ("thm:edge", ``TwoCycleChains.edge_equivalence),
   ("thm:mimic", ``TwoCycleChains.mimic_bounds),
   ("thm:mimic", ``TwoCycleChains.mimic_coordinates),
   ("thm:mimic", ``TwoCycleChains.mimic_cycle),
   ("thm:mimic", ``TwoCycleChains.edge_like_chain),
   ("prop:cancel", ``TwoCycleChains.cancellation_bounds),
   ("prop:cancel", ``TwoCycleChains.cancellation_coordinates),
   ("prop:cancel", ``TwoCycleChains.cancellation_identity),
   ("prop:cancel", ``TwoCycleChains.cancellation_with_spacer),
   ("lem:four", ``TwoCycleChains.edge4_row_sum),
   ("lem:four", ``TwoCycleChains.cycle4_row_sum),
   ("lem:four", ``TwoCycleChains.root_middle_values),
   ("lem:four", ``TwoCycleChains.root_middle_real),
   ("thm:four", ``TwoCycleChains.sharp_conditional_values),
   ("thm:four", ``TwoCycleChains.sharp_conditional_gap),
   ("cor:quintet", ``TwoCycleChains.no_merge_below_value),
   ("cor:quintet", ``TwoCycleChains.sharp_quintet_gap),
   ("cor:quintet", ``TwoCycleChains.sharp_quintet_distinction),
   ("thm:image", ``TwoCycleChains.half_image_forward),
   ("thm:image", ``TwoCycleChains.half_image_inverse),
   ("thm:image", ``TwoCycleChains.half_image_iff),
   ("thm:image", ``TwoCycleChains.half_image_unique),
   ("cor:algorithm", ``TwoCycleChains.single_cycle_compression),
   ("thm:count", ``TwoCycleChains.two_kernel_coordinates),
   ("thm:count", ``TwoCycleChains.collision_region_open),
   ("thm:count", ``TwoCycleChains.count_witness_coordinates),
   ("thm:count", ``TwoCycleChains.count_witness_interior),
   ("thm:count", ``TwoCycleChains.open_count_equivalence),
   ("thm:allcounts", ``TwoCycleChains.many_kernel_coordinates),
   ("thm:allcounts", ``TwoCycleChains.many_region_open),
   ("thm:allcounts", ``TwoCycleChains.padded_many_zero),
   ("thm:allcounts", ``TwoCycleChains.padded_zero_interior),
   ("thm:allcounts", ``TwoCycleChains.many_region_nonempty),
   ("thm:allcounts", ``TwoCycleChains.arbitrary_count_equivalence),
   ("lem:response", ``TwoCycleChains.edge_response),
   ("lem:response", ``TwoCycleChains.cycle_response),
   ("thm:summary", ``TwoCycleChains.chain_response),
   ("thm:summary", ``TwoCycleChains.chain_triple),
   ("thm:summary", ``TwoCycleChains.summary_append),
   ("thm:summary", ``TwoCycleChains.summary_iff),
   ("thm:probes", ``TwoCycleChains.graft3_eq),
   ("thm:probes", ``TwoCycleChains.graft4_eq),
   ("thm:probes", ``TwoCycleChains.tests_iff),
   ("prop:order", ``TwoCycleChains.separated_swap),
   ("thm:obstruction", ``TwoCycleChains.replace_by_edge),
   ("thm:obstruction", ``TwoCycleChains.cycle_identity),
   ("thm:obstruction", ``TwoCycleChains.single_obstruction),
   ("thm:obstruction", ``TwoCycleChains.single_not_edge),
   ("lem:window", ``TwoCycleChains.window_root),
   ("lem:window", ``TwoCycleChains.window_image),
   ("lem:window", ``TwoCycleChains.window_shift),
   ("thm:universal", ``TwoCycleChains.fixed_coordinates),
   ("thm:universal", ``TwoCycleChains.second_coordinates),
   ("thm:universal", ``TwoCycleChains.universal_mimic),
   ("lem:rank", ``TwoCycleChains.reference_det),
   ("lem:rank", ``TwoCycleChains.regular_open),
   ("lem:rank", ``TwoCycleChains.regular_dense),
   ("lem:rank", ``TwoCycleChains.regular_image),
   ("prop:absorb", ``TwoCycleChains.local_absorption),
   ("thm:generic", ``TwoCycleChains.regular_padding),
   ("thm:generic", ``TwoCycleChains.generic_extra_cycles),
   ("thm:context", ``TwoCycleChains.calibrated_probes),
   ("thm:separate", ``TwoCycleChains.distinct_outsiders),
   ("thm:hidden", ``TwoCycleChains.indistinguishable_blocks)]

elab "#verify_chains" : command => do
  let env ← getEnv
  let included : List Name := [`TwoCycleChains, `TwoCycleChains.Absorb, `TwoCycleChains.Ambiguity, `TwoCycleChains.ArbitraryCount, `TwoCycleChains.BlockDefs, `TwoCycleChains.Boundary, `TwoCycleChains.Context, `TwoCycleChains.ContextDefs, `TwoCycleChains.Defs, `TwoCycleChains.Image, `TwoCycleChains.Main, `TwoCycleChains.Mimic, `TwoCycleChains.MimicDefs, `TwoCycleChains.MimicWindow, `TwoCycleChains.Ordinary, `TwoCycleChains.Probes, `TwoCycleChains.Rank, `TwoCycleChains.Regular, `TwoCycleChains.Response, `TwoCycleChains.ResponseDefs, `TwoCycleChains.Solution]
  let required : List Name := [`TwoCycleChainsChallenge.cycle_reduction, `TwoCycleChainsChallenge.cycle_nonnegative, `TwoCycleChainsChallenge.cycle_row_sum, `TwoCycleChainsChallenge.survive2_strict, `TwoCycleChainsChallenge.kernel_multiplication, `TwoCycleChainsChallenge.chain_formula, `TwoCycleChainsChallenge.chain_permutation, `TwoCycleChainsChallenge.kernel_coordinates, `TwoCycleChainsChallenge.contextual_equivalence, `TwoCycleChainsChallenge.edge_equivalence, `TwoCycleChainsChallenge.mimic_bounds, `TwoCycleChainsChallenge.mimic_coordinates, `TwoCycleChainsChallenge.mimic_cycle, `TwoCycleChainsChallenge.edge_like_chain, `TwoCycleChainsChallenge.cancellation_bounds, `TwoCycleChainsChallenge.cancellation_coordinates, `TwoCycleChainsChallenge.cancellation_identity, `TwoCycleChainsChallenge.cancellation_with_spacer, `TwoCycleChainsChallenge.edge4_row_sum, `TwoCycleChainsChallenge.cycle4_row_sum, `TwoCycleChainsChallenge.root_middle_values, `TwoCycleChainsChallenge.root_middle_real, `TwoCycleChainsChallenge.sharp_conditional_values, `TwoCycleChainsChallenge.sharp_conditional_gap, `TwoCycleChainsChallenge.no_merge_below_value, `TwoCycleChainsChallenge.sharp_quintet_gap, `TwoCycleChainsChallenge.sharp_quintet_distinction, `TwoCycleChainsChallenge.half_image_forward, `TwoCycleChainsChallenge.half_image_inverse, `TwoCycleChainsChallenge.half_image_iff, `TwoCycleChainsChallenge.half_image_unique, `TwoCycleChainsChallenge.single_cycle_compression, `TwoCycleChainsChallenge.two_kernel_coordinates, `TwoCycleChainsChallenge.collision_region_open, `TwoCycleChainsChallenge.count_witness_coordinates, `TwoCycleChainsChallenge.count_witness_interior, `TwoCycleChainsChallenge.open_count_equivalence, `TwoCycleChainsChallenge.many_kernel_coordinates, `TwoCycleChainsChallenge.many_region_open, `TwoCycleChainsChallenge.padded_many_zero, `TwoCycleChainsChallenge.padded_zero_interior, `TwoCycleChainsChallenge.many_region_nonempty, `TwoCycleChainsChallenge.arbitrary_count_equivalence, `TwoCycleChainsChallenge.edge_response, `TwoCycleChainsChallenge.cycle_response, `TwoCycleChainsChallenge.chain_response, `TwoCycleChainsChallenge.chain_triple, `TwoCycleChainsChallenge.summary_append, `TwoCycleChainsChallenge.summary_iff, `TwoCycleChainsChallenge.graft3_eq, `TwoCycleChainsChallenge.graft4_eq, `TwoCycleChainsChallenge.tests_iff, `TwoCycleChainsChallenge.separated_swap, `TwoCycleChainsChallenge.replace_by_edge, `TwoCycleChainsChallenge.cycle_identity, `TwoCycleChainsChallenge.single_obstruction, `TwoCycleChainsChallenge.single_not_edge, `TwoCycleChainsChallenge.window_root, `TwoCycleChainsChallenge.window_image, `TwoCycleChainsChallenge.window_shift, `TwoCycleChainsChallenge.fixed_coordinates, `TwoCycleChainsChallenge.second_coordinates, `TwoCycleChainsChallenge.universal_mimic, `TwoCycleChainsChallenge.reference_det, `TwoCycleChainsChallenge.regular_open, `TwoCycleChainsChallenge.regular_dense, `TwoCycleChainsChallenge.regular_image, `TwoCycleChainsChallenge.local_absorption, `TwoCycleChainsChallenge.regular_padding, `TwoCycleChainsChallenge.generic_extra_cycles, `TwoCycleChainsChallenge.calibrated_probes, `TwoCycleChainsChallenge.distinct_outsiders, `TwoCycleChainsChallenge.indistinguishable_blocks]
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

#verify_chains
