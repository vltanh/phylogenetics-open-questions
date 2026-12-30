module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all FrequencyUniqueness
import all FrequencyUniqueness.Allocation
import all FrequencyUniqueness.Boundary
import all FrequencyUniqueness.ClockDefs
import all FrequencyUniqueness.Clocks
import all FrequencyUniqueness.Conditional
import all FrequencyUniqueness.Conditioning
import all FrequencyUniqueness.Consequences
import all FrequencyUniqueness.Defs
import all FrequencyUniqueness.Envelope
import all FrequencyUniqueness.Epoch
import all FrequencyUniqueness.EpochDefs
import all FrequencyUniqueness.Kingman
import all FrequencyUniqueness.Limit
import all FrequencyUniqueness.Main
import all FrequencyUniqueness.Matching
import all FrequencyUniqueness.Phase
import all FrequencyUniqueness.Rare
import all FrequencyUniqueness.SamplingDefs
import all FrequencyUniqueness.Shores
import all FrequencyUniqueness.Weights
import all FrequencyUniqueness.Solution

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
  [("lem:shores", ``FrequencyUniqueness.contains_minimal),
   ("lem:shores", ``FrequencyUniqueness.minimal_shores_disjoint),
   ("lem:shores", ``FrequencyUniqueness.matrix_witness_packing),
   ("thm:homo", ``FrequencyUniqueness.both_homozygotes_unique),
   ("cor:certificate", ``FrequencyUniqueness.witness_certificate_unique),
   ("lem:matching", ``FrequencyUniqueness.matching_no_hit_exact),
   ("lem:matching", ``FrequencyUniqueness.no_hit_probability_le),
   ("lem:matching", ``FrequencyUniqueness.no_hit_product),
   ("lem:matching", ``FrequencyUniqueness.no_hit_exponential),
   ("thm:main", ``FrequencyUniqueness.filtered_uniqueness_exact_bound),
   ("thm:main", ``FrequencyUniqueness.filtered_uniqueness_bound),
   ("cor:root", ``FrequencyUniqueness.rooted_implies_compatible),
   ("cor:root", ``FrequencyUniqueness.unique_rooted),
   ("cor:root", ``FrequencyUniqueness.rooted_failure_subset),
   ("cor:root", ``FrequencyUniqueness.rooted_filtered),
   ("cor:exp", ``FrequencyUniqueness.filtered_uniqueness_exponential),
   ("cor:rate", ``FrequencyUniqueness.balanced_rate),
   ("cor:rate", ``FrequencyUniqueness.balanced_limit),
   ("prop:private", ``FrequencyUniqueness.relocate_compatible),
   ("prop:private", ``FrequencyUniqueness.private_pair_ambiguous),
   ("prop:private", ``FrequencyUniqueness.relocate_rooted),
   ("prop:private", ``FrequencyUniqueness.private_separation),
   ("lem:clades", ``FrequencyUniqueness.clade_compatibility),
   ("lem:clades", ``FrequencyUniqueness.pendant_delay),
   ("lem:weights", ``FrequencyUniqueness.sum_weights),
   ("lem:weights", ``FrequencyUniqueness.miss_formula),
   ("lem:weights", ``FrequencyUniqueness.miss_nonneg),
   ("lem:weights", ``FrequencyUniqueness.miss_le_one),
   ("lem:weights", ``FrequencyUniqueness.miss_bound),
   ("lem:blocks", ``FrequencyUniqueness.marked_mass),
   ("lem:blocks", ``FrequencyUniqueness.success_range),
   ("lem:blocks", ``FrequencyUniqueness.block_bound),
   ("thm:tree", ``FrequencyUniqueness.good_deficit),
   ("thm:tree", ``FrequencyUniqueness.tree_bound),
   ("lem:clock", ``FrequencyUniqueness.clock_marginals),
   ("lem:short", ``FrequencyUniqueness.pair_short),
   ("lem:short", ``FrequencyUniqueness.external_short),
   ("lem:short", ``FrequencyUniqueness.mean_penalty),
   ("thm:fixed", ``FrequencyUniqueness.kingman_bound),
   ("thm:fixed", ``FrequencyUniqueness.kingman_sqrt),
   ("cor:scale", ``FrequencyUniqueness.subexponential_nonunique),
   ("thm:counter", ``FrequencyUniqueness.quadratic_scale),
   ("thm:counter", ``FrequencyUniqueness.quadratic_small),
   ("thm:counter", ``FrequencyUniqueness.quadratic_nonunique),
   ("thm:counter", ``FrequencyUniqueness.kingman_counterexample),
   ("lem:epochs", ``FrequencyUniqueness.solo_eq),
   ("lem:epochs", ``FrequencyUniqueness.apart_eq),
   ("lem:epochs", ``FrequencyUniqueness.epoch_marginal),
   ("prop:dual", ``FrequencyUniqueness.epoch_bound),
   ("lem:mixture", ``FrequencyUniqueness.mixture),
   ("lem:mixture", ``FrequencyUniqueness.tilt),
   ("lem:mixture", ``FrequencyUniqueness.likelihood_ratio),
   ("lem:mean", ``FrequencyUniqueness.partition_pos),
   ("lem:mean", ``FrequencyUniqueness.allocation_mean),
   ("lem:active", ``FrequencyUniqueness.active_bound),
   ("thm:conditioned", ``FrequencyUniqueness.conditioned_bound),
   ("cor:poisson", ``FrequencyUniqueness.conditioned_quadratic),
   ("cor:poisson", ``FrequencyUniqueness.poisson_counterexample)]

elab "#verify_phasing" : command => do
  let env ← getEnv
  let included : List Name := [`FrequencyUniqueness,
    `FrequencyUniqueness.Allocation,
    `FrequencyUniqueness.Boundary,
    `FrequencyUniqueness.ClockDefs,
    `FrequencyUniqueness.Clocks,
    `FrequencyUniqueness.Conditional,
    `FrequencyUniqueness.Conditioning,
    `FrequencyUniqueness.Consequences,
    `FrequencyUniqueness.Defs,
    `FrequencyUniqueness.Envelope,
    `FrequencyUniqueness.Epoch,
    `FrequencyUniqueness.EpochDefs,
    `FrequencyUniqueness.Kingman,
    `FrequencyUniqueness.Limit,
    `FrequencyUniqueness.Main,
    `FrequencyUniqueness.Matching,
    `FrequencyUniqueness.Phase,
    `FrequencyUniqueness.Rare,
    `FrequencyUniqueness.SamplingDefs,
    `FrequencyUniqueness.Shores,
    `FrequencyUniqueness.Weights,
    `FrequencyUniqueness.Solution]
  let required : List Name := [`FrequencyUniquenessChallenge.minimal_cover,
    `FrequencyUniquenessChallenge.disjoint_witnesses,
    `FrequencyUniquenessChallenge.witness_budget,
    `FrequencyUniquenessChallenge.homozygote_uniqueness,
    `FrequencyUniquenessChallenge.witness_certificate,
    `FrequencyUniquenessChallenge.fixed_shore_probability,
    `FrequencyUniquenessChallenge.no_hit_probability_le,
    `FrequencyUniquenessChallenge.fixed_shore_product,
    `FrequencyUniquenessChallenge.fixed_shore_exponential,
    `FrequencyUniquenessChallenge.data_dependent_bound,
    `FrequencyUniquenessChallenge.uniform_frequency_bound,
    `FrequencyUniquenessChallenge.rooted_implies_compatible,
    `FrequencyUniquenessChallenge.unique_rooted,
    `FrequencyUniquenessChallenge.rooted_failure_subset,
    `FrequencyUniquenessChallenge.rooted_filtered,
    `FrequencyUniquenessChallenge.exponential_frequency_bound,
    `FrequencyUniquenessChallenge.balanced_rate,
    `FrequencyUniquenessChallenge.balanced_limit,
    `FrequencyUniquenessChallenge.relocate_compatible,
    `FrequencyUniquenessChallenge.private_mutation_obstruction,
    `FrequencyUniquenessChallenge.relocate_rooted,
    `FrequencyUniquenessChallenge.private_separation,
    `FrequencyUniquenessChallenge.clade_compatibility,
    `FrequencyUniquenessChallenge.pendant_delay,
    `FrequencyUniquenessChallenge.sum_weights,
    `FrequencyUniquenessChallenge.miss_formula,
    `FrequencyUniquenessChallenge.miss_nonneg,
    `FrequencyUniquenessChallenge.miss_le_one,
    `FrequencyUniquenessChallenge.miss_bound,
    `FrequencyUniquenessChallenge.marked_mass,
    `FrequencyUniquenessChallenge.success_range,
    `FrequencyUniquenessChallenge.block_bound,
    `FrequencyUniquenessChallenge.good_deficit,
    `FrequencyUniquenessChallenge.tree_bound,
    `FrequencyUniquenessChallenge.clock_marginals,
    `FrequencyUniquenessChallenge.pair_short,
    `FrequencyUniquenessChallenge.external_short,
    `FrequencyUniquenessChallenge.mean_penalty,
    `FrequencyUniquenessChallenge.kingman_bound,
    `FrequencyUniquenessChallenge.kingman_sqrt,
    `FrequencyUniquenessChallenge.subexponential_nonunique,
    `FrequencyUniquenessChallenge.quadratic_scale,
    `FrequencyUniquenessChallenge.quadratic_small,
    `FrequencyUniquenessChallenge.quadratic_nonunique,
    `FrequencyUniquenessChallenge.kingman_counterexample,
    `FrequencyUniquenessChallenge.solo_eq,
    `FrequencyUniquenessChallenge.apart_eq,
    `FrequencyUniquenessChallenge.epoch_marginal,
    `FrequencyUniquenessChallenge.epoch_bound,
    `FrequencyUniquenessChallenge.mixture,
    `FrequencyUniquenessChallenge.tilt,
    `FrequencyUniquenessChallenge.likelihood_ratio,
    `FrequencyUniquenessChallenge.partition_pos,
    `FrequencyUniquenessChallenge.allocation_mean,
    `FrequencyUniquenessChallenge.active_bound,
    `FrequencyUniquenessChallenge.conditioned_bound,
    `FrequencyUniquenessChallenge.conditioned_quadratic,
    `FrequencyUniquenessChallenge.poisson_counterexample]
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

#verify_phasing
