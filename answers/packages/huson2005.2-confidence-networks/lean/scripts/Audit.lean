module
public meta import Lean.Elab.Command
import all ConfidenceNetworks
import all ConfidenceNetworks.Balance
import all ConfidenceNetworks.Blocks
import all ConfidenceNetworks.Cdf
import all ConfidenceNetworks.Circular
import all ConfidenceNetworks.Coin
import all ConfidenceNetworks.Condition
import all ConfidenceNetworks.Contrasts
import all ConfidenceNetworks.Defs
import all ConfidenceNetworks.Distance
import all ConfidenceNetworks.Fair
import all ConfidenceNetworks.Gaussian
import all ConfidenceNetworks.GroupedDefs
import all ConfidenceNetworks.Groups
import all ConfidenceNetworks.Helmert
import all ConfidenceNetworks.Lottery
import all ConfidenceNetworks.Maximum
import all ConfidenceNetworks.Order
import all ConfidenceNetworks.Rectangle
import all ConfidenceNetworks.Results
import all ConfidenceNetworks.Scores
import all ConfidenceNetworks.SiteDefs
import all ConfidenceNetworks.SitePower
import all ConfidenceNetworks.Sites
import all ConfidenceNetworks.Solution
import all ConfidenceNetworks.Statements
import all ConfidenceNetworks.Student
import all ConfidenceNetworks.Uniform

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
  [("lem:helmert", ``ConfidenceNetworks.weighted_gaussian_contrasts),
   ("thm:rectangle", ``ConfidenceNetworks.exact_rectangle),
   ("thm:marginal", ``ConfidenceNetworks.marginal_formula),
   ("thm:balance", ``ConfidenceNetworks.balance_criterion),
   ("lem:circular", ``ConfidenceNetworks.circular_column_inverse),
   ("cor:selection", ``ConfidenceNetworks.same_data_projection),
   ("cor:selection", ``ConfidenceNetworks.independent_selection),
   ("lem:helmert", ``ConfidenceNetworks.transformed_sample),
   ("lem:rank", ``ConfidenceNetworks.rank_coin),
   ("lem:rank", ``ConfidenceNetworks.uniform_rank),
   ("lem:circular", ``ConfidenceNetworks.circular_linear_inverse),
   ("thm:groups", ``ConfidenceNetworks.grouped_rectangle),
   ("thm:groups", ``ConfidenceNetworks.grouped_balance),
   ("lem:site", ``ConfidenceNetworks.site_interval),
   ("lem:tie", ``ConfidenceNetworks.fair_coverage),
   ("lem:site", ``ConfidenceNetworks.site_randomization),
   ("thm:sites", ``ConfidenceNetworks.site_marginal),
   ("thm:sites", ``ConfidenceNetworks.site_network),
   ("prop:mean", ``ConfidenceNetworks.bounded_mean),
   ("prop:mean", ``ConfidenceNetworks.signed_mean),
   ("prop:pair", ``ConfidenceNetworks.log_ratio),
   ("prop:pair", ``ConfidenceNetworks.circular_site),
   ("thm:power", ``ConfidenceNetworks.affinity_lt),
   ("thm:power", ``ConfidenceNetworks.site_power)]

elab "#audit_splits" : command => do
  let env ← getEnv
  let included : List Name := [`ConfidenceNetworks, `ConfidenceNetworks.Balance, `ConfidenceNetworks.Blocks, `ConfidenceNetworks.Cdf, `ConfidenceNetworks.Circular, `ConfidenceNetworks.Coin, `ConfidenceNetworks.Condition, `ConfidenceNetworks.Contrasts, `ConfidenceNetworks.Defs, `ConfidenceNetworks.Distance, `ConfidenceNetworks.Fair, `ConfidenceNetworks.Gaussian, `ConfidenceNetworks.GroupedDefs, `ConfidenceNetworks.Groups, `ConfidenceNetworks.Helmert, `ConfidenceNetworks.Lottery, `ConfidenceNetworks.Maximum, `ConfidenceNetworks.Order, `ConfidenceNetworks.Rectangle, `ConfidenceNetworks.Results, `ConfidenceNetworks.Scores, `ConfidenceNetworks.SiteDefs, `ConfidenceNetworks.SitePower, `ConfidenceNetworks.Sites, `ConfidenceNetworks.Solution, `ConfidenceNetworks.Statements, `ConfidenceNetworks.Student, `ConfidenceNetworks.Uniform]
  let required : List Name := [`ConfidenceNetworksChallenge.weighted_gaussian_contrasts, `ConfidenceNetworksChallenge.exact_rectangle, `ConfidenceNetworksChallenge.marginal_formula, `ConfidenceNetworksChallenge.balance_criterion, `ConfidenceNetworksChallenge.circular_column_inverse, `ConfidenceNetworksChallenge.same_data_projection, `ConfidenceNetworksChallenge.independent_selection, `ConfidenceNetworksChallenge.transformed_sample, `ConfidenceNetworksChallenge.rank_coin, `ConfidenceNetworksChallenge.uniform_rank, `ConfidenceNetworksChallenge.circular_linear_inverse, `ConfidenceNetworksChallenge.grouped_rectangle, `ConfidenceNetworksChallenge.grouped_balance, `ConfidenceNetworksChallenge.site_interval, `ConfidenceNetworksChallenge.fair_coverage, `ConfidenceNetworksChallenge.site_randomization, `ConfidenceNetworksChallenge.site_marginal, `ConfidenceNetworksChallenge.site_network, `ConfidenceNetworksChallenge.bounded_mean, `ConfidenceNetworksChallenge.signed_mean, `ConfidenceNetworksChallenge.log_ratio, `ConfidenceNetworksChallenge.circular_site, `ConfidenceNetworksChallenge.affinity_lt, `ConfidenceNetworksChallenge.site_power]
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

#audit_splits
