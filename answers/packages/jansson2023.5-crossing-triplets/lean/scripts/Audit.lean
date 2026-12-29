module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all CladeTriplets
import all CladeTriplets.Arithmetic
import all CladeTriplets.Batch
import all CladeTriplets.BatchDefs
import all CladeTriplets.Boxes
import all CladeTriplets.Cells
import all CladeTriplets.Comb
import all CladeTriplets.Covers
import all CladeTriplets.Defs
import all CladeTriplets.Dense
import all CladeTriplets.Estimate
import all CladeTriplets.FanDefs
import all CladeTriplets.Intervals
import all CladeTriplets.Inversions
import all CladeTriplets.Moments
import all CladeTriplets.Overlay
import all CladeTriplets.Paths
import all CladeTriplets.Patterns
import all CladeTriplets.Profile
import all CladeTriplets.Readout
import all CladeTriplets.Results
import all CladeTriplets.Reverse
import all CladeTriplets.Sort
import all CladeTriplets.Sparse
import all CladeTriplets.Stops
import all CladeTriplets.Sweep
import all CladeTriplets.Telescoping
import all CladeTriplets.Vote
import all CladeTriplets.Work
import all CladeTriplets.Solution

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
  [("lem:strip", ``CladeTriplets.same_dense),
   ("lem:strip", ``CladeTriplets.opp_dense),
   ("lem:strip", ``CladeTriplets.resolved_mass),
   ("lem:strip", ``CladeTriplets.strip_arithmetic),
   ("thm:tel", ``CladeTriplets.opposite_sparse),
   ("thm:tel", ``CladeTriplets.same_sparse),
   ("lem:mom", ``CladeTriplets.child_moments),
   ("lem:mom", ``CladeTriplets.carried_or_path),
   ("lem:mom", ``CladeTriplets.path_work_sharp),
   ("lem:mom", ``CladeTriplets.path_work),
   ("thm:main", ``CladeTriplets.sparse_distance),
   ("prop:examples", ``CladeTriplets.comb_exists),
   ("prop:examples", ``CladeTriplets.comb_distance),
   ("prop:examples", ``CladeTriplets.inversion_stable),
   ("prop:examples", ``CladeTriplets.inversion_reduction),
   ("lem:sweep", ``CladeTriplets.sweep_step),
   ("lem:sweep", ``CladeTriplets.scan_exists),
   ("lem:overlay", ``CladeTriplets.append_cut),
   ("lem:overlay", ``CladeTriplets.erase_gain),
   ("lem:overlay", ``CladeTriplets.scan_work),
   ("lem:overlay", ``CladeTriplets.scan_count),
   ("thm:ordered", ``CladeTriplets.reverse_scan_exists),
   ("thm:ordered", ``CladeTriplets.sweep_agree),
   ("thm:ordered", ``CladeTriplets.sweep_opp),
   ("thm:ordered", ``CladeTriplets.sweep_distance),
   ("lem:major", ``CladeTriplets.third_formula),
   ("lem:major", ``CladeTriplets.repeat_formula),
   ("lem:major", ``CladeTriplets.joint_formula),
   ("lem:major", ``CladeTriplets.total_mass),
   ("lem:fancell", ``CladeTriplets.cell_formula),
   ("lem:fancell", ``CladeTriplets.unique_fan_cell),
   ("lem:fancell", ``CladeTriplets.fan_dense),
   ("thm:batch", ``CladeTriplets.fan_omission),
   ("thm:batch", ``CladeTriplets.same_omission),
   ("thm:batch", ``CladeTriplets.fan_batch),
   ("thm:batch", ``CladeTriplets.same_batch),
   ("thm:batch", ``CladeTriplets.fan_distance),
   ("thm:batch", ``CladeTriplets.batch_distance),
   ("lem:work", ``CladeTriplets.slot_total),
   ("lem:work", ``CladeTriplets.batch_work),
   ("lem:rank", ``CladeTriplets.rank_prefix),
   ("lem:rank", ``CladeTriplets.rectangle_prefix),
   ("lem:profile", ``CladeTriplets.profile_counts)]

elab "#verify_cladetriplets" : command => do
  let env ← getEnv
  let included : List Name := [`CladeTriplets,
    `CladeTriplets.Arithmetic,
    `CladeTriplets.Batch,
    `CladeTriplets.BatchDefs,
    `CladeTriplets.Boxes,
    `CladeTriplets.Cells,
    `CladeTriplets.Comb,
    `CladeTriplets.Covers,
    `CladeTriplets.Defs,
    `CladeTriplets.Dense,
    `CladeTriplets.Estimate,
    `CladeTriplets.FanDefs,
    `CladeTriplets.Intervals,
    `CladeTriplets.Inversions,
    `CladeTriplets.Moments,
    `CladeTriplets.Overlay,
    `CladeTriplets.Paths,
    `CladeTriplets.Patterns,
    `CladeTriplets.Profile,
    `CladeTriplets.Readout,
    `CladeTriplets.Results,
    `CladeTriplets.Reverse,
    `CladeTriplets.Sort,
    `CladeTriplets.Sparse,
    `CladeTriplets.Stops,
    `CladeTriplets.Sweep,
    `CladeTriplets.Telescoping,
    `CladeTriplets.Vote,
    `CladeTriplets.Work,
    `CladeTriplets.Solution]
  let required : List Name := [`CladeTripletsChallenge.same_dense,
    `CladeTripletsChallenge.opp_dense,
    `CladeTripletsChallenge.resolved_mass,
    `CladeTripletsChallenge.strip_arithmetic,
    `CladeTripletsChallenge.opposite_sparse,
    `CladeTripletsChallenge.same_sparse,
    `CladeTripletsChallenge.child_moments,
    `CladeTripletsChallenge.carried_or_path,
    `CladeTripletsChallenge.path_work_sharp,
    `CladeTripletsChallenge.path_work,
    `CladeTripletsChallenge.sparse_distance,
    `CladeTripletsChallenge.comb_exists,
    `CladeTripletsChallenge.comb_distance,
    `CladeTripletsChallenge.inversion_stable,
    `CladeTripletsChallenge.inversion_reduction,
    `CladeTripletsChallenge.sweep_step,
    `CladeTripletsChallenge.scan_exists,
    `CladeTripletsChallenge.append_cut,
    `CladeTripletsChallenge.erase_gain,
    `CladeTripletsChallenge.scan_work,
    `CladeTripletsChallenge.scan_count,
    `CladeTripletsChallenge.reverse_scan_exists,
    `CladeTripletsChallenge.sweep_agree,
    `CladeTripletsChallenge.sweep_opp,
    `CladeTripletsChallenge.sweep_distance,
    `CladeTripletsChallenge.third_formula,
    `CladeTripletsChallenge.repeat_formula,
    `CladeTripletsChallenge.joint_formula,
    `CladeTripletsChallenge.total_mass,
    `CladeTripletsChallenge.cell_formula,
    `CladeTripletsChallenge.unique_fan_cell,
    `CladeTripletsChallenge.fan_dense,
    `CladeTripletsChallenge.fan_omission,
    `CladeTripletsChallenge.same_omission,
    `CladeTripletsChallenge.fan_batch,
    `CladeTripletsChallenge.same_batch,
    `CladeTripletsChallenge.fan_distance,
    `CladeTripletsChallenge.batch_distance,
    `CladeTripletsChallenge.slot_total,
    `CladeTripletsChallenge.batch_work,
    `CladeTripletsChallenge.rank_prefix,
    `CladeTripletsChallenge.rectangle_prefix,
    `CladeTripletsChallenge.profile_counts]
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

#verify_cladetriplets
