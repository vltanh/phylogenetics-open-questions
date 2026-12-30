module
public meta import Lean.Elab.Command
import all ReticulationMoments
import all ReticulationMoments.Best
import all ReticulationMoments.Bucket
import all ReticulationMoments.Channel
import all ReticulationMoments.Corollaries
import all ReticulationMoments.Defs
import all ReticulationMoments.Finite
import all ReticulationMoments.Gaussian
import all ReticulationMoments.Gram
import all ReticulationMoments.Grid
import all ReticulationMoments.Inference
import all ReticulationMoments.Loss
import all ReticulationMoments.Optimal
import all ReticulationMoments.Pair
import all ReticulationMoments.PairDefs
import all ReticulationMoments.Paths
import all ReticulationMoments.Positive
import all ReticulationMoments.Rank
import all ReticulationMoments.Rectangle
import all ReticulationMoments.Rules
import all ReticulationMoments.Solution
import all ReticulationMoments.Spectral
import all ReticulationMoments.Tensor
import all ReticulationMoments.Terms
import all ReticulationMoments.Variation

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
  [("thm:moments", ``ReticulationMoments.Proof.rectangular_moments_suffice),
   ("thm:moments", ``ReticulationMoments.Proof.rectangular_moments_recover),
   ("thm:fresh", ``ReticulationMoments.Proof.fresh_draws_equal_means),
   ("thm:atoms", ``ReticulationMoments.Proof.gaussian_grid_exists),
   ("thm:atoms", ``ReticulationMoments.Proof.joint_atom_lower_bound),
   ("thm:gap", ``ReticulationMoments.Proof.two_site_tv),
   ("thm:bucket", ``ReticulationMoments.Proof.eliminate_one),
   ("thm:moments", ``ReticulationMoments.Proof.recovery_by_inversion),
   ("thm:atoms", ``ReticulationMoments.Proof.signed_atom_lower_bound),
   ("thm:atoms", ``ReticulationMoments.Proof.distinct_grid),
   ("thm:atoms", ``ReticulationMoments.Proof.adaptive_grid),
   ("thm:atoms", ``ReticulationMoments.Proof.grid_minimal),
   ("thm:profile", ``ReticulationMoments.Proof.count_bound),
   ("thm:profile", ``ReticulationMoments.Proof.count_attained),
   ("thm:best", ``ReticulationMoments.Proof.best_sandwich),
   ("thm:example", ``ReticulationMoments.Proof.pair_comparison)]

elab "#verify_reticulationmoments" : command => do
  let env ← getEnv
  let included : List Name := [`ReticulationMoments, `ReticulationMoments.Best, `ReticulationMoments.Bucket, `ReticulationMoments.Channel, `ReticulationMoments.Corollaries, `ReticulationMoments.Defs, `ReticulationMoments.Finite, `ReticulationMoments.Gaussian, `ReticulationMoments.Gram, `ReticulationMoments.Grid, `ReticulationMoments.Inference, `ReticulationMoments.Loss, `ReticulationMoments.Optimal, `ReticulationMoments.Pair, `ReticulationMoments.PairDefs, `ReticulationMoments.Paths, `ReticulationMoments.Positive, `ReticulationMoments.Rank, `ReticulationMoments.Rectangle, `ReticulationMoments.Rules, `ReticulationMoments.Solution, `ReticulationMoments.Spectral, `ReticulationMoments.Tensor, `ReticulationMoments.Terms, `ReticulationMoments.Variation]
  let required : List Name := [`ReticulationMomentsChallenge.rectangular_moments_suffice, `ReticulationMomentsChallenge.rectangular_moments_recover, `ReticulationMomentsChallenge.fresh_draws_equal_means, `ReticulationMomentsChallenge.gaussian_grid_exists, `ReticulationMomentsChallenge.joint_atom_lower_bound, `ReticulationMomentsChallenge.two_site_tv, `ReticulationMomentsChallenge.eliminate_one, `ReticulationMomentsChallenge.recovery_by_inversion, `ReticulationMomentsChallenge.signed_atom_lower_bound, `ReticulationMomentsChallenge.distinct_grid, `ReticulationMomentsChallenge.adaptive_grid, `ReticulationMomentsChallenge.grid_minimal, `ReticulationMomentsChallenge.count_bound, `ReticulationMomentsChallenge.count_attained, `ReticulationMomentsChallenge.best_sandwich, `ReticulationMomentsChallenge.pair_comparison]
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

#verify_reticulationmoments
