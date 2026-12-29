module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all Regularization
import all Regularization.Criterion
import all Regularization.Equivalence
import all Regularization.Model
import all Regularization.ReachDefs
import all Regularization.Readout
import all Regularization.Realization
import all Regularization.Verified
import all Regularization.Solution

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
  [("lem:read", ``Regularization.unique_minimal_iff),
   ("lem:read", ``Regularization.row_spec),
   ("lem:read", ``Regularization.table_closed),
   ("lem:read", ``Regularization.sparse_readout),
   ("lem:read", ``Regularization.graph_exact),
   ("lem:realize", ``Regularization.table_realization),
   ("lem:realize", ``Regularization.exact_realization),
   ("lem:iso", ``Regularization.retained_isomorphism),
   ("lem:iso", ``Regularization.full_iff_table),
   ("lem:forced", ``Regularization.anchored_comparison_equivalence),
   ("lem:forced", ``Regularization.sparse_observation_forces_mask_containment),
   ("lem:forced", ``Regularization.horn_closed_under_intersection),
   ("lem:forced", ``Regularization.least_horn_mask),
   ("lem:forced", ``Regularization.leastTable_closed),
   ("lem:forced", ``Regularization.leastTable_forced),
   ("lem:forced", ``Regularization.leastTable_exact_of_exists),
   ("thm:consistent", ``Regularization.exact_consistency),
   ("lem:support", ``Regularization.unsupported_pair_mask_is_new),
   ("lem:support", ``Regularization.missing_support_invisible_iff),
   ("lem:support", ``Regularization.support_possible),
   ("thm:spectrum", ``Regularization.jointly_possible),
   ("thm:spectrum", ``Regularization.support_families),
   ("thm:spectrum", ``Regularization.support_spectrum),
   ("lem:expand", ``Regularization.one_extra_rule_closure),
   ("lem:expand", ``Regularization.changed_mask_contains_new_leaf),
   ("lem:expand", ``Regularization.new_leaf_removes_old_cluster),
   ("lem:expand", ``Regularization.membership_possible),
   ("thm:table", ``Regularization.same_support_and_masks_fix_cluster_family),
   ("thm:table", ``Regularization.exact_sparse_uniqueness_criterion),
   ("thm:table", ``Regularization.least_table_uniqueness),
   ("thm:table", ``Regularization.no_change_forces_table),
   ("thm:criterion", ``Regularization.regularization_criterion),
   ("cor:full", ``Regularization.full_criterion)]

elab "#verify_regularization" : command => do
  let env ← getEnv
  let included : List Name := [`Regularization,
    `Regularization.Criterion,
    `Regularization.Equivalence,
    `Regularization.Model,
    `Regularization.ReachDefs,
    `Regularization.Readout,
    `Regularization.Realization,
    `Regularization.Verified,
    `Regularization.Solution]
  let required : List Name := [`RegularizationChallenge.unique_minimal_iff,
    `RegularizationChallenge.row_spec,
    `RegularizationChallenge.table_closed,
    `RegularizationChallenge.sparse_readout,
    `RegularizationChallenge.graph_exact,
    `RegularizationChallenge.table_realization,
    `RegularizationChallenge.exact_realization,
    `RegularizationChallenge.retained_isomorphism,
    `RegularizationChallenge.full_iff_table,
    `RegularizationChallenge.anchored_comparison_equivalence,
    `RegularizationChallenge.sparse_observation_forces_mask_containment,
    `RegularizationChallenge.horn_closed_under_intersection,
    `RegularizationChallenge.least_horn_mask,
    `RegularizationChallenge.leastTable_closed,
    `RegularizationChallenge.leastTable_forced,
    `RegularizationChallenge.leastTable_exact_of_exists,
    `RegularizationChallenge.exact_consistency,
    `RegularizationChallenge.unsupported_pair_mask_is_new,
    `RegularizationChallenge.missing_support_invisible_iff,
    `RegularizationChallenge.support_possible,
    `RegularizationChallenge.jointly_possible,
    `RegularizationChallenge.support_families,
    `RegularizationChallenge.support_spectrum,
    `RegularizationChallenge.one_extra_rule_closure,
    `RegularizationChallenge.changed_mask_contains_new_leaf,
    `RegularizationChallenge.new_leaf_removes_old_cluster,
    `RegularizationChallenge.membership_possible,
    `RegularizationChallenge.same_support_and_masks_fix_cluster_family,
    `RegularizationChallenge.exact_sparse_uniqueness_criterion,
    `RegularizationChallenge.least_table_uniqueness,
    `RegularizationChallenge.no_change_forces_table,
    `RegularizationChallenge.regularization_criterion,
    `RegularizationChallenge.full_criterion]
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

#verify_regularization
