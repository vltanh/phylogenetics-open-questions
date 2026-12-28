module
public meta import Lean.Elab.Command
import all RareLandscape.Atoms
import all RareLandscape.Bound
import all RareLandscape.Cluster
import all RareLandscape.Coarea
import all RareLandscape.Compact
import all RareLandscape.Defs
import all RareLandscape.Error
import all RareLandscape.Jump
import all RareLandscape.Kernel
import all RareLandscape.KernelBase
import all RareLandscape.KernelDefs
import all RareLandscape.KernelMarginal
import all RareLandscape.KernelProbability
import all RareLandscape.KernelReset
import all RareLandscape.Linear
import all RareLandscape.Main
import all RareLandscape.Maximum
import all RareLandscape.Mean
import all RareLandscape.Min
import all RareLandscape.Moments
import all RareLandscape.NNI
import all RareLandscape.NNIBinary
import all RareLandscape.NNICenter
import all RareLandscape.NNIDifference
import all RareLandscape.NNIForest
import all RareLandscape.NNIMove
import all RareLandscape.NNIProduct
import all RareLandscape.NNITie
import all RareLandscape.NNIUpper
import all RareLandscape.Near
import all RareLandscape.Polynomial
import all RareLandscape.Power
import all RareLandscape.Profile
import all RareLandscape.Proxy
import all RareLandscape.Ranking
import all RareLandscape.Scaling
import all RareLandscape.ScalingPos
import all RareLandscape.ScalingShape
import all RareLandscape.Series
import all RareLandscape.Slope
import all RareLandscape.Stochastic
import all RareLandscape.StochasticBase
import all RareLandscape.Tree
import all RareLandscape.TreeColor
import all RareLandscape.TreePath
import all RareLandscape.Trial
import all RareLandscape.Vanish
import all RareLandscape.Solution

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
  [("lem:twocolors", ``RareLandscapeProof.two_state_cost),
   ("lem:twocolors", ``RareLandscapeProof.metric_lower),
   ("thm:mp", ``RareLandscapeProof.mean_parsimony),
   ("lem:poly", ``RareLandscapeProof.shortest_polynomial),
   ("lem:poly", ``RareLandscapeProof.polynomial_lead),
   ("lem:poly", ``RareLandscapeProof.transition_lead),
   ("lem:poly", ``RareLandscapeProof.K_cut),
   ("lem:poly", ``RareLandscapeProof.K_sub_truth),
   ("lem:poly", ``RareLandscapeProof.K_lower),
   ("lem:poly", ``RareLandscapeProof.K_pos),
   ("lem:reset", ``RareLandscapeProof.fit_const_gap),
   ("lem:competitive", ``RareLandscapeProof.competitive_lengths),
   ("thm:profile", ``RareLandscapeProof.profile_expansion),
   ("thm:profile", ``RareLandscapeProof.near_optimal_map),
   ("thm:profile", ``RareLandscapeProof.near_exists),
   ("thm:profile", ``RareLandscapeProof.attained_scale),
   ("thm:profile", ``RareLandscapeProof.total_length),
   ("thm:profile", ``RareLandscapeProof.simplex_max),
   ("thm:profile", ``RareLandscapeProof.cluster_sequence),
   ("cor:rank", ``RareLandscapeProof.profile_equal_K),
   ("cor:rank", ``RareLandscapeProof.profile_strict),
   ("cor:rank", ``RareLandscapeProof.strict_of_cut),
   ("cor:nni", ``RareLandscapeProof.nni_tie),
   ("cor:nni", ``RareLandscapeProof.nni_penalty),
   ("cor:nni", ``RareLandscapeProof.nni_polynomials)]

elab "#verify_landscape" : command => do
  let env ← getEnv
  let included : List Name := [`RareLandscape.Atoms, `RareLandscape.Bound, `RareLandscape.Cluster, `RareLandscape.Coarea, `RareLandscape.Compact, `RareLandscape.Defs, `RareLandscape.Error, `RareLandscape.Jump, `RareLandscape.Kernel, `RareLandscape.KernelBase, `RareLandscape.KernelDefs, `RareLandscape.KernelMarginal, `RareLandscape.KernelProbability, `RareLandscape.KernelReset, `RareLandscape.Linear, `RareLandscape.Main, `RareLandscape.Maximum, `RareLandscape.Mean, `RareLandscape.Min, `RareLandscape.Moments, `RareLandscape.NNI, `RareLandscape.NNIBinary, `RareLandscape.NNICenter, `RareLandscape.NNIDifference, `RareLandscape.NNIForest, `RareLandscape.NNIMove, `RareLandscape.NNIProduct, `RareLandscape.NNITie, `RareLandscape.NNIUpper, `RareLandscape.Near, `RareLandscape.Polynomial, `RareLandscape.Power, `RareLandscape.Profile, `RareLandscape.Proxy, `RareLandscape.Ranking, `RareLandscape.Scaling, `RareLandscape.ScalingPos, `RareLandscape.ScalingShape, `RareLandscape.Series, `RareLandscape.Slope, `RareLandscape.Stochastic, `RareLandscape.StochasticBase, `RareLandscape.Tree, `RareLandscape.TreeColor, `RareLandscape.TreePath, `RareLandscape.Trial, `RareLandscape.Vanish, `RareLandscape.Solution]
  let required : List Name := [`RareLandscapeChallenge.two_state_cost, `RareLandscapeChallenge.mean_parsimony, `RareLandscapeChallenge.shortest_polynomial, `RareLandscapeChallenge.competitive_lengths, `RareLandscapeChallenge.profile_expansion, `RareLandscapeChallenge.total_length, `RareLandscapeChallenge.nni_tie, `RareLandscapeChallenge.fit_const_gap, `RareLandscapeChallenge.K_cut, `RareLandscapeChallenge.K_sub_truth, `RareLandscapeChallenge.K_lower, `RareLandscapeChallenge.K_pos, `RareLandscapeChallenge.near_exists, `RareLandscapeChallenge.attained_scale, `RareLandscapeChallenge.simplex_max, `RareLandscapeChallenge.cluster_sequence, `RareLandscapeChallenge.profile_equal_K, `RareLandscapeChallenge.profile_strict, `RareLandscapeChallenge.strict_of_cut, `RareLandscapeChallenge.nni_penalty, `RareLandscapeChallenge.nni_polynomials]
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

#verify_landscape
