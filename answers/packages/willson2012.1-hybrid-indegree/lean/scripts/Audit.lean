module
public meta import Lean.Elab.Command
import all HybridIndegree
import all HybridIndegree.Basic
import all HybridIndegree.Defs
import all HybridIndegree.Displayed
import all HybridIndegree.Mixed
import all HybridIndegree.Model
import all HybridIndegree.OneFork
import all HybridIndegree.OneForkDefs
import all HybridIndegree.OneForkGraph
import all HybridIndegree.OneForkInverse
import all HybridIndegree.OneForkKernel
import all HybridIndegree.Positive
import all HybridIndegree.PrivateForks
import all HybridIndegree.Recovery
import all HybridIndegree.Solution
import all HybridIndegree.Star
import all HybridIndegree.StarResults
import all HybridIndegree.Unknown
import all HybridIndegree.UnknownDefs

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
  [("thm:main", ``HybridIndegree.normal_network_tree_average_identifiable),
   ("thm:rank", ``HybridIndegree.external_rows_recover_inheritance),
   ("thm:rank", ``HybridIndegree.unknown_inheritance_from_observed_rank),
   ("thm:rank", ``HybridIndegree.mixed_inheritance),
   ("thm:forks", ``HybridIndegree.unknown_inheritance_from_private_forks),
   ("thm:interval", ``HybridIndegree.one_side_interval),
   ("thm:fibers", ``HybridIndegree.star_observations_iff),
   ("thm:fibers", ``HybridIndegree.star_fiber_reweight),
   ("thm:fibers", ``HybridIndegree.star_reweight_observations),
   ("thm:fibers", ``HybridIndegree.star_positive_reweight_iff),
   ("lem:unique", ``HybridIndegree.kernel_covariance),
   ("lem:unique", ``HybridIndegree.covariance_unique),
   ("lem:unique", ``HybridIndegree.treeAverageDistance_eq),
   ("lem:unique", ``HybridIndegree.Covariance.root_zero),
   ("lem:unique", ``HybridIndegree.Covariance.root_distance),
   ("lem:unique", ``HybridIndegree.Covariance.covariance_from_distance),
   ("lem:unique", ``HybridIndegree.expectation_kernel),
   ("lem:witness", ``HybridIndegree.NormalNetwork.exists_normal_witness),
   ("lem:witness", ``HybridIndegree.Covariance.normal_path_self),
   ("lem:witness", ``HybridIndegree.Covariance.parent_average),
   ("lem:witness", ``HybridIndegree.Covariance.normal_path_other),
   ("lem:witness", ``HybridIndegree.Covariance.normal_paths_cross),
   ("lem:witness", ``HybridIndegree.Covariance.fork),
   ("lem:hybrid", ``HybridIndegree.NormalNetwork.hybrid_witness_identity),
   ("lem:hybrid", ``HybridIndegree.NormalNetwork.hybrid_parent_recovery),
   ("thm:main", ``HybridIndegree.NormalNetwork.weights_identifiable),
   ("lem:positive", ``HybridIndegree.kernel_posSemidef),
   ("lem:positive", ``HybridIndegree.Covariance.common_ancestor_weights),
   ("lem:positive", ``HybridIndegree.incomparable_kernel_posDef)]

elab "#verify_hybridindegree" : command => do
  let env ← getEnv
  let included : List Name := [`HybridIndegree, `HybridIndegree.Basic, `HybridIndegree.Defs, `HybridIndegree.Displayed, `HybridIndegree.Mixed, `HybridIndegree.Model, `HybridIndegree.OneFork, `HybridIndegree.OneForkDefs, `HybridIndegree.OneForkGraph, `HybridIndegree.OneForkInverse, `HybridIndegree.OneForkKernel, `HybridIndegree.Positive, `HybridIndegree.PrivateForks, `HybridIndegree.Recovery, `HybridIndegree.Solution, `HybridIndegree.Star, `HybridIndegree.StarResults, `HybridIndegree.Unknown, `HybridIndegree.UnknownDefs]
  let required : List Name := [`HybridIndegreeChallenge.normal_network_tree_average_identifiable, `HybridIndegreeChallenge.external_rows_recover_inheritance, `HybridIndegreeChallenge.unknown_inheritance_from_observed_rank, `HybridIndegreeChallenge.mixed_inheritance, `HybridIndegreeChallenge.unknown_inheritance_from_private_forks, `HybridIndegreeChallenge.one_side_interval, `HybridIndegreeChallenge.star_observations_iff, `HybridIndegreeChallenge.star_fiber_reweight, `HybridIndegreeChallenge.star_reweight_observations, `HybridIndegreeChallenge.star_positive_reweight_iff]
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

#verify_hybridindegree
