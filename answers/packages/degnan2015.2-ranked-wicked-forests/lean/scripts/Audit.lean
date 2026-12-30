module
public meta import Lean.Elab.Command
import all RankedForests
import all RankedForests.Classification
import all RankedForests.Coverage
import all RankedForests.Defs
import all RankedForests.Intervals
import all RankedForests.Main
import all RankedForests.Permutation
import all RankedForests.Polynomial
import all RankedForests.Renaming
import all RankedForests.Sign
import all RankedForests.Solution
import all RankedForests.Transport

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
  [("lem:polys", ``RankedForests.peval_group),
   ("lem:polys", ``RankedForests.samePoly_sound),
   ("lem:polys", ``RankedForests.peval_append),
   ("lem:polys", ``RankedForests.peval_scale),
   ("lem:polys", ``RankedForests.peval_difference),
   ("lem:small", ``RankedForests.small_certificates),
   ("lem:small", ``RankedForests.certificate_nonneg),
   ("lem:small", ``RankedForests.small_dominance),
   ("prop:formulas", ``RankedForests.five_polynomials),
   ("thm:region", ``RankedForests.pair_region),
   ("prop:witness", ``RankedForests.witness_parameters),
   ("prop:witness", ``RankedForests.witness_values),
   ("prop:witness", ``RankedForests.five_wicked),
   ("thm:min", ``RankedForests.minimum_taxa),
   ("lem:transport", ``RankedForests.exchange_below),
   ("lem:transport", ``RankedForests.masks_bounded),
   ("lem:transport", ``RankedForests.swap_rankings),
   ("lem:transport", ``RankedForests.lineage_permutation),
   ("lem:transport", ``RankedForests.exchange_state),
   ("lem:transport", ``RankedForests.exchange_allowed),
   ("lem:transport", ``RankedForests.exchange_rate),
   ("lem:transport", ``RankedForests.exchange_transfer),
   ("lem:transport", ``RankedForests.exchange_polynomial),
   ("lem:transport", ``RankedForests.swap_injective),
   ("lem:transport", ``RankedForests.relabel_mem),
   ("lem:transport", ``RankedForests.relabel_injective),
   ("lem:transport", ``RankedForests.relabel_polynomial),
   ("lem:transport", ``RankedForests.relabel_wicked),
   ("lem:transport", ``RankedForests.normalize_rank),
   ("lem:screen", ``RankedForests.canonical_pair),
   ("lem:screen", ``RankedForests.canonical_iff),
   ("lem:screen", ``RankedForests.partner_unique),
   ("thm:classification", ``RankedForests.five_pair_criterion),
   ("thm:classification", ``RankedForests.unique_partner),
   ("thm:classification", ``RankedForests.forest_bound),
   ("thm:classification", ``RankedForests.forest_attains),
   ("prop:boundary", ``RankedForests.collapsed_margin),
   ("prop:boundary", ``RankedForests.linear_margin),
   ("prop:boundary", ``RankedForests.slope_bounds),
   ("prop:boundary", ``RankedForests.earliest_interval),
   ("prop:boundary", ``RankedForests.boundary_loss),
   ("thm:projection", ``RankedForests.terminal_necessary),
   ("thm:projection", ``RankedForests.terminal_sufficient),
   ("thm:projection", ``RankedForests.terminal_projection)]

elab "#verify_rankedforests" : command => do
  let env ← getEnv
  let included : List Name := [`RankedForests,
    `RankedForests.Classification,
    `RankedForests.Coverage,
    `RankedForests.Defs,
    `RankedForests.Intervals,
    `RankedForests.Main,
    `RankedForests.Permutation,
    `RankedForests.Polynomial,
    `RankedForests.Renaming,
    `RankedForests.Sign,
    `RankedForests.Solution,
    `RankedForests.Transport]
  let required : List Name := [`RankedForestsChallenge.peval_group,
    `RankedForestsChallenge.samePoly_sound,
    `RankedForestsChallenge.peval_append,
    `RankedForestsChallenge.peval_scale,
    `RankedForestsChallenge.peval_difference,
    `RankedForestsChallenge.small_certificates,
    `RankedForestsChallenge.certificate_nonneg,
    `RankedForestsChallenge.small_dominance,
    `RankedForestsChallenge.five_polynomials,
    `RankedForestsChallenge.pair_region,
    `RankedForestsChallenge.witness_parameters,
    `RankedForestsChallenge.witness_values,
    `RankedForestsChallenge.five_wicked,
    `RankedForestsChallenge.minimum_taxa,
    `RankedForestsChallenge.exchange_below,
    `RankedForestsChallenge.masks_bounded,
    `RankedForestsChallenge.swap_rankings,
    `RankedForestsChallenge.lineage_permutation,
    `RankedForestsChallenge.exchange_state,
    `RankedForestsChallenge.exchange_allowed,
    `RankedForestsChallenge.exchange_rate,
    `RankedForestsChallenge.exchange_transfer,
    `RankedForestsChallenge.exchange_polynomial,
    `RankedForestsChallenge.swap_injective,
    `RankedForestsChallenge.relabel_mem,
    `RankedForestsChallenge.relabel_injective,
    `RankedForestsChallenge.relabel_polynomial,
    `RankedForestsChallenge.relabel_wicked,
    `RankedForestsChallenge.normalize_rank,
    `RankedForestsChallenge.canonical_pair,
    `RankedForestsChallenge.canonical_iff,
    `RankedForestsChallenge.partner_unique,
    `RankedForestsChallenge.five_pair_criterion,
    `RankedForestsChallenge.unique_partner,
    `RankedForestsChallenge.forest_bound,
    `RankedForestsChallenge.forest_attains,
    `RankedForestsChallenge.collapsed_margin,
    `RankedForestsChallenge.linear_margin,
    `RankedForestsChallenge.slope_bounds,
    `RankedForestsChallenge.earliest_interval,
    `RankedForestsChallenge.boundary_loss,
    `RankedForestsChallenge.terminal_necessary,
    `RankedForestsChallenge.terminal_sufficient,
    `RankedForestsChallenge.terminal_projection]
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

#verify_rankedforests
