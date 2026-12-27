module
public meta import Lean.Elab.Command
import all NetworkFit.Defs
import all NetworkFit.Finite
import all NetworkFit.FourCycle
import all NetworkFit.GridDefs
import all NetworkFit.Main
import all NetworkFit.Predictive
import all NetworkFit.Profile
import all NetworkFit.Shared
import all NetworkFit.Solution
import all NetworkFit.TreeRay
import all WholeGeneML.Core
import all WholeGeneML.Coalescent
import all WholeGeneML.Blend
import all WholeGeneML.Integrate
import all WholeGeneML.Mergers
import all WholeGeneML.Network
import all WholeGeneML.Transfer
import all WholeGeneML.Traverse
import all WholeGeneML.Search
import all WholeGeneML.Depth
import all WholeGeneML.Grid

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
  [("prop:mean", ``NetworkFit.evidence_nonneg),
   ("prop:mean", ``NetworkFit.evidence_mean),
   ("prop:mean", ``NetworkFit.finite_markov),
   ("thm:profile", ``NetworkFit.profile_lower),
   ("thm:profile", ``NetworkFit.profile_valid),
   ("thm:profile", ``NetworkFit.certificate_valid),
   ("thm:profile", ``NetworkFit.profile_antitone),
   ("thm:profile", ``NetworkFit.fitted_point_upper),
   ("prop:training", ``NetworkFit.training_valid),
   ("prop:polya", ``NetworkFit.predictive_positive),
   ("prop:polya", ``NetworkFit.predictive_normalized),
   ("prop:polya", ``NetworkFit.polya_positive),
   ("prop:polya", ``NetworkFit.polya_normalized),
   ("prop:polya", ``NetworkFit.polya_closed),
   ("prop:polya", ``NetworkFit.universal_mass),
   ("prop:polya", ``NetworkFit.iid_count_likelihood),
   ("prop:polya", ``NetworkFit.iid_projection),
   ("thm:ray", ``NetworkFit.rayFit_bounds),
   ("thm:ray", ``NetworkFit.ray_maximum),
   ("thm:ray", ``NetworkFit.rayEnvelope_positive),
   ("thm:ray", ``NetworkFit.tree_ray_envelope),
   ("thm:envelope", ``NetworkFit.envelope_certificate),
   ("thm:envelope", ``NetworkFit.lower_le_profile),
   ("thm:cycleimage", ``NetworkFit.cycle_formula),
   ("thm:cycleimage", ``NetworkFit.cycle_image),
   ("thm:cycleimage", ``NetworkFit.cycle_fibre),
   ("thm:cycleprofile", ``NetworkFit.cycle_fit_feasible),
   ("thm:cycleprofile", ``NetworkFit.cycle_fit_maximum),
   ("thm:cycleprofile", ``NetworkFit.cycleEnvelope_positive),
   ("thm:cycleprofile", ``NetworkFit.cycle_supremum),
   ("prop:cycleunion", ``NetworkFit.cycle_order_union),
   ("prop:size", ``NetworkFit.nested_size_valid),
   ("prop:limits", ``NetworkFit.product_invalid),
   ("prop:limits", ``NetworkFit.relaxation_gap),
   ("prop:limits", ``NetworkFit.saturated_no_power),
   ("prop:limits", ``NetworkFit.mixture_dominated),
   ("lem:gridrows", ``NetworkFit.grid_rows),
   ("thm:grid", ``NetworkFit.grid_minimum),
   ("thm:grid", ``NetworkFit.grid_certificate),
   ("thm:grid", ``NetworkFit.grid_bracket),
   ("thm:grid", ``NetworkFit.grid_validity),
   ("thm:converge", ``NetworkFit.grid_convergence)]

elab "#verify_networkfit" : command => do
  let env ← getEnv
  let included : List Name := [`NetworkFit.Defs, `NetworkFit.Finite, `NetworkFit.FourCycle, `NetworkFit.GridDefs, `NetworkFit.Main, `NetworkFit.Predictive, `NetworkFit.Profile, `NetworkFit.Shared, `NetworkFit.Solution, `NetworkFit.TreeRay, `WholeGeneML.Core, `WholeGeneML.Coalescent, `WholeGeneML.Blend, `WholeGeneML.Integrate, `WholeGeneML.Mergers, `WholeGeneML.Network, `WholeGeneML.Transfer, `WholeGeneML.Traverse, `WholeGeneML.Search, `WholeGeneML.Depth, `WholeGeneML.Grid]
  let required : List Name := [`NetworkFitChallenge.evidence_nonneg, `NetworkFitChallenge.evidence_mean, `NetworkFitChallenge.finite_markov, `NetworkFitChallenge.profile_lower, `NetworkFitChallenge.profile_valid, `NetworkFitChallenge.certificate_valid, `NetworkFitChallenge.profile_antitone, `NetworkFitChallenge.fitted_point_upper, `NetworkFitChallenge.training_valid, `NetworkFitChallenge.predictive_positive, `NetworkFitChallenge.predictive_normalized, `NetworkFitChallenge.polya_positive, `NetworkFitChallenge.polya_normalized, `NetworkFitChallenge.polya_closed, `NetworkFitChallenge.universal_mass, `NetworkFitChallenge.iid_count_likelihood, `NetworkFitChallenge.iid_projection, `NetworkFitChallenge.rayFit_bounds, `NetworkFitChallenge.ray_maximum, `NetworkFitChallenge.rayEnvelope_positive, `NetworkFitChallenge.tree_ray_envelope, `NetworkFitChallenge.envelope_certificate, `NetworkFitChallenge.lower_le_profile, `NetworkFitChallenge.cycle_formula, `NetworkFitChallenge.cycle_image, `NetworkFitChallenge.cycle_fibre, `NetworkFitChallenge.cycle_fit_feasible, `NetworkFitChallenge.cycle_fit_maximum, `NetworkFitChallenge.cycleEnvelope_positive, `NetworkFitChallenge.cycle_supremum, `NetworkFitChallenge.cycle_order_union, `NetworkFitChallenge.nested_size_valid, `NetworkFitChallenge.product_invalid, `NetworkFitChallenge.relaxation_gap, `NetworkFitChallenge.saturated_no_power, `NetworkFitChallenge.mixture_dominated, `NetworkFitChallenge.grid_rows, `NetworkFitChallenge.grid_minimum, `NetworkFitChallenge.grid_certificate, `NetworkFitChallenge.grid_bracket, `NetworkFitChallenge.grid_validity, `NetworkFitChallenge.grid_convergence]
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

#verify_networkfit
