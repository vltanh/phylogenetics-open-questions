module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all GraphPruning
import all GraphPruning.AggregationDefs
import all GraphPruning.Births
import all GraphPruning.Ceiling
import all GraphPruning.Comparison
import all GraphPruning.Condition
import all GraphPruning.Defs
import all GraphPruning.Forest
import all GraphPruning.Generator
import all GraphPruning.Limits
import all GraphPruning.Main
import all GraphPruning.MomentDefs
import all GraphPruning.Moments
import all GraphPruning.Pass
import all GraphPruning.Precision
import all GraphPruning.Routing
import all GraphPruning.Survival
import all GraphPruning.TableDefs
import all GraphPruning.Solution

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
  [("prop:local", ``GraphPruning.Proof.coalescence_generator),
   ("prop:local", ``GraphPruning.Proof.one_carrier_generator),
   ("prop:local", ``GraphPruning.Proof.migration_generator),
   ("prop:local", ``GraphPruning.Proof.pulse_generator),
   ("thm:forest", ``GraphPruning.Proof.rises),
   ("thm:forest", ``GraphPruning.Proof.settled),
   ("thm:forest", ``GraphPruning.Proof.forest_pruning),
   ("lem:births", ``GraphPruning.Proof.family_product),
   ("lem:births", ``GraphPruning.Proof.yule_moment),
   ("lem:births", ``GraphPruning.Proof.yule_pruning_bound),
   ("lem:births", ``GraphPruning.Proof.yule_overflow),
   ("lem:births", ``GraphPruning.Proof.overflow_limit),
   ("lem:births", ``GraphPruning.Proof.admissible_radius),
   ("prop:tilt", ``GraphPruning.Proof.ascertainment_tilt),
   ("prop:tilt", ``GraphPruning.Proof.countable_tilt),
   ("prop:tilt", ``GraphPruning.Proof.waiting_time),
   ("prop:counts", ``GraphPruning.Proof.count_total),
   ("prop:counts", ``GraphPruning.Proof.all_counts),
   ("prop:counts", ``GraphPruning.Proof.pulse_labels),
   ("prop:counts", ``GraphPruning.Proof.pulse_order),
   ("thm:blocks", ``GraphPruning.Proof.block_deriv),
   ("thm:blocks", ``GraphPruning.Proof.slope_deriv),
   ("thm:blocks", ``GraphPruning.Proof.spend_red),
   ("thm:blocks", ``GraphPruning.Proof.spend_white),
   ("thm:blocks", ``GraphPruning.Proof.reset_identity),
   ("thm:blocks", ``GraphPruning.Proof.move_identity),
   ("thm:blocks", ``GraphPruning.Proof.branch_identity),
   ("thm:blocks", ``GraphPruning.Proof.merge_identity),
   ("thm:blocks", ``GraphPruning.Proof.moment_generator),
   ("lem:comparison", ``GraphPruning.Proof.tangent_le),
   ("lem:comparison", ``GraphPruning.Proof.deriv_term),
   ("lem:comparison", ``GraphPruning.Proof.apply_mono),
   ("lem:comparison", ``GraphPruning.Proof.deriv_sum),
   ("lem:comparison", ``GraphPruning.Proof.section_zero),
   ("lem:comparison", ``GraphPruning.Proof.exp_update),
   ("lem:comparison", ``GraphPruning.Proof.section_le),
   ("thm:certificate", ``GraphPruning.Proof.exp_ceiling),
   ("thm:certificate", ``GraphPruning.Proof.table_certificate),
   ("prop:mass", ``GraphPruning.Proof.event_mass),
   ("prop:mass", ``GraphPruning.Proof.commute_step),
   ("prop:mass", ``GraphPruning.Proof.commute_power),
   ("prop:mass", ``GraphPruning.Proof.survival_mass),
   ("thm:retention", ``GraphPruning.Proof.retention),
   ("thm:retention", ``GraphPruning.Proof.missing_mass),
   ("thm:precision", ``GraphPruning.Proof.relative_width),
   ("thm:precision", ``GraphPruning.Proof.refine_cost),
   ("thm:precision", ``GraphPruning.Proof.refine_limit),
   ("thm:precision", ``GraphPruning.Proof.yule_loss_limit),
   ("prop:prior", ``GraphPruning.Proof.multilocus),
   ("prop:prior", ``GraphPruning.Proof.posterior_bounds),
   ("prop:prior", ``GraphPruning.Proof.posterior_relative)]

elab "#verify_pruning" : command => do
  let env ← getEnv
  let included : List Name := [`GraphPruning,
    `GraphPruning.AggregationDefs,
    `GraphPruning.Births,
    `GraphPruning.Ceiling,
    `GraphPruning.Comparison,
    `GraphPruning.Condition,
    `GraphPruning.Defs,
    `GraphPruning.Forest,
    `GraphPruning.Generator,
    `GraphPruning.Limits,
    `GraphPruning.Main,
    `GraphPruning.MomentDefs,
    `GraphPruning.Moments,
    `GraphPruning.Pass,
    `GraphPruning.Precision,
    `GraphPruning.Routing,
    `GraphPruning.Survival,
    `GraphPruning.TableDefs,
    `GraphPruning.Solution]
  let required : List Name := [`GraphPruning.coalescence_generator,
    `GraphPruning.one_carrier_generator,
    `GraphPruning.migration_generator,
    `GraphPruning.pulse_generator,
    `GraphPruning.rises,
    `GraphPruning.settled,
    `GraphPruning.forest_pruning,
    `GraphPruning.family_product,
    `GraphPruning.yule_moment,
    `GraphPruning.yule_pruning_bound,
    `GraphPruning.yule_overflow,
    `GraphPruning.overflow_limit,
    `GraphPruning.admissible_radius,
    `GraphPruning.ascertainment_tilt,
    `GraphPruning.countable_tilt,
    `GraphPruning.waiting_time,
    `GraphPruning.count_total,
    `GraphPruning.all_counts,
    `GraphPruning.pulse_labels,
    `GraphPruning.pulse_order,
    `GraphPruning.block_deriv,
    `GraphPruning.slope_deriv,
    `GraphPruning.spend_red,
    `GraphPruning.spend_white,
    `GraphPruning.reset_identity,
    `GraphPruning.move_identity,
    `GraphPruning.branch_identity,
    `GraphPruning.merge_identity,
    `GraphPruning.moment_generator,
    `GraphPruning.tangent_le,
    `GraphPruning.deriv_term,
    `GraphPruning.apply_mono,
    `GraphPruning.deriv_sum,
    `GraphPruning.section_zero,
    `GraphPruning.exp_update,
    `GraphPruning.section_le,
    `GraphPruning.exp_ceiling,
    `GraphPruning.table_certificate,
    `GraphPruning.event_mass,
    `GraphPruning.commute_step,
    `GraphPruning.commute_power,
    `GraphPruning.survival_mass,
    `GraphPruning.retention,
    `GraphPruning.missing_mass,
    `GraphPruning.relative_width,
    `GraphPruning.refine_cost,
    `GraphPruning.refine_limit,
    `GraphPruning.yule_loss_limit,
    `GraphPruning.multilocus,
    `GraphPruning.posterior_bounds,
    `GraphPruning.posterior_relative]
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

#verify_pruning
