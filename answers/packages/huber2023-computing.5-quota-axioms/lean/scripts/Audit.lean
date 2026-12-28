module
public meta import Lean.Elab.Command
import all QuotaConsensus
import all QuotaConsensus.Anonymous
import all QuotaConsensus.Coalition
import all QuotaConsensus.Core
import all QuotaConsensus.CostDefs
import all QuotaConsensus.Costs
import all QuotaConsensus.Coverage
import all QuotaConsensus.Defs
import all QuotaConsensus.Distinct
import all QuotaConsensus.Extend
import all QuotaConsensus.Intersections
import all QuotaConsensus.Obstructions
import all QuotaConsensus.Pooling
import all QuotaConsensus.QuotaDefs
import all QuotaConsensus.Repair
import all QuotaConsensus.Sharp
import all QuotaConsensus.Small
import all QuotaConsensus.Solution
import all QuotaConsensus.Stability
import all QuotaConsensus.Thresholds
import all QuotaConsensus.Veto
import all QuotaConsensus.Voting
import all QuotaConsensus.Weights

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
  [("thm:rational", ``QuotaConsensus.universal_iff),
   ("thm:rational", ``QuotaConsensus.consensus_compatible),
   ("thm:repairs", ``QuotaConsensus.canonical_repairs),
   ("cor:example", ``QuotaConsensus.published_lemma_counterexample),
   ("cor:example", ``QuotaConsensus.distinctProfile_ok),
   ("cor:example", ``QuotaConsensus.distinctProfile_injective),
   ("cor:example", ``QuotaConsensus.quarters_ok),
   ("thm:coalition", ``QuotaConsensus.representation),
   ("thm:coalition", ``QuotaConsensus.sufficient),
   ("thm:coalition", ``QuotaConsensus.necessary),
   ("thm:coalition", ``QuotaConsensus.unique_family),
   ("thm:tiny", ``QuotaConsensus.singleton_rule),
   ("thm:tiny", ``QuotaConsensus.pair_representation),
   ("thm:extension", ``QuotaConsensus.stable_extension),
   ("lem:symmetry", ``QuotaConsensus.anonymity_iff),
   ("lem:symmetry", ``QuotaConsensus.responsiveness_iff),
   ("thm:bounds", ``QuotaConsensus.anonymous_bounds),
   ("thm:thresholds", ``QuotaConsensus.threshold_characterization),
   ("thm:majority", ``QuotaConsensus.majority_principles),
   ("thm:majority", ``QuotaConsensus.majority_consensus),
   ("thm:majority", ``QuotaConsensus.majority_greatest),
   ("thm:veto", ``QuotaConsensus.veto_characterization),
   ("thm:veto", ``QuotaConsensus.strict_characterization),
   ("thm:pooling", ``QuotaConsensus.pooling_characterization),
   ("lem:distinct", ``QuotaConsensus.distinct_test),
   ("thm:fixed", ``QuotaConsensus.fixed_size),
   ("thm:real", ``QuotaConsensus.weighted_admissible),
   ("thm:real", ``QuotaConsensus.exact_real_quotas),
   ("lem:domain", ``QuotaConsensus.repair_domain),
   ("thm:repairs", ``QuotaConsensus.real_repairs),
   ("lem:mixed", ``QuotaConsensus.mixed_valid),
   ("lem:mixed", ``QuotaConsensus.mixed_cost),
   ("thm:optimal", ``QuotaConsensus.best_mixed),
   ("thm:optimal", ``QuotaConsensus.optimal_iff)]

elab "#verify_quotaconsensus" : command => do
  let env ← getEnv
  let included : List Name := [`QuotaConsensus, `QuotaConsensus.Anonymous, `QuotaConsensus.Coalition, `QuotaConsensus.Core, `QuotaConsensus.CostDefs, `QuotaConsensus.Costs, `QuotaConsensus.Coverage, `QuotaConsensus.Defs, `QuotaConsensus.Distinct, `QuotaConsensus.Extend, `QuotaConsensus.Intersections, `QuotaConsensus.Obstructions, `QuotaConsensus.Pooling, `QuotaConsensus.QuotaDefs, `QuotaConsensus.Repair, `QuotaConsensus.Sharp, `QuotaConsensus.Small, `QuotaConsensus.Solution, `QuotaConsensus.Stability, `QuotaConsensus.Thresholds, `QuotaConsensus.Veto, `QuotaConsensus.Voting, `QuotaConsensus.Weights]
  let required : List Name := [`QuotaConsensusChallenge.universal_iff, `QuotaConsensusChallenge.consensus_compatible, `QuotaConsensusChallenge.canonical_repairs, `QuotaConsensusChallenge.published_lemma_counterexample, `QuotaConsensusChallenge.distinctProfile_ok, `QuotaConsensusChallenge.distinctProfile_injective, `QuotaConsensusChallenge.quarters_ok, `QuotaConsensusChallenge.representation, `QuotaConsensusChallenge.sufficient, `QuotaConsensusChallenge.necessary, `QuotaConsensusChallenge.unique_family, `QuotaConsensusChallenge.singleton_rule, `QuotaConsensusChallenge.pair_representation, `QuotaConsensusChallenge.stable_extension, `QuotaConsensusChallenge.anonymity_iff, `QuotaConsensusChallenge.responsiveness_iff, `QuotaConsensusChallenge.anonymous_bounds, `QuotaConsensusChallenge.threshold_characterization, `QuotaConsensusChallenge.majority_principles, `QuotaConsensusChallenge.majority_consensus, `QuotaConsensusChallenge.majority_greatest, `QuotaConsensusChallenge.veto_characterization, `QuotaConsensusChallenge.strict_characterization, `QuotaConsensusChallenge.pooling_characterization, `QuotaConsensusChallenge.distinct_test, `QuotaConsensusChallenge.fixed_size, `QuotaConsensusChallenge.weighted_admissible, `QuotaConsensusChallenge.exact_real_quotas, `QuotaConsensusChallenge.repair_domain, `QuotaConsensusChallenge.real_repairs, `QuotaConsensusChallenge.mixed_valid, `QuotaConsensusChallenge.mixed_cost, `QuotaConsensusChallenge.best_mixed, `QuotaConsensusChallenge.optimal_iff]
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

#verify_quotaconsensus
