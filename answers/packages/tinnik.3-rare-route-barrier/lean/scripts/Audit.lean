module
public meta import Lean.Elab.Command
import all RareRoute
import all RareRoute.BitLaw
import all RareRoute.Cherry
import all RareRoute.Contraction
import all RareRoute.Distances
import all RareRoute.Graph
import all RareRoute.Inference
import all RareRoute.InferenceDefs
import all RareRoute.Main
import all RareRoute.Model
import all RareRoute.Moments
import all RareRoute.Quartet
import all RareRoute.Reporting
import all RareRoute.Routing
import all RareRoute.Solution
import all RareRoute.Survival
import all RareRoute.Testing
import all RareRoute.Trace
import all RareRoute.Trees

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
  [("thm:graph", ``RareRoute.Graph.arc_rank_increases),
   ("thm:graph", ``RareRoute.Graph.vertex_count),
   ("thm:graph", ``RareRoute.Graph.arc_count),
   ("thm:graph", ``RareRoute.Graph.leaf_count),
   ("thm:graph", ``RareRoute.Graph.cyclomatic_count),
   ("thm:graph", ``RareRoute.Graph.core_connected),
   ("thm:graph", ``RareRoute.Graph.bridge_iff_pendant),
   ("thm:graph", ``RareRoute.Graph.arc_clock_decreases),
   ("thm:routes", ``RareRoute.Graph.terminalExit_eq_zero_iff),
   ("thm:routes", ``RareRoute.Graph.full_contraction_is_emittedRaw),
   ("thm:routes", ``RareRoute.Graph.nonrare_literal_contractions_agree),
   ("thm:routes", ``RareRoute.Graph.rare_literal_contractions_distinct),
   ("thm:routes", ``RareRoute.sourceMass_continue),
   ("thm:routes", ``RareRoute.sourceMass_exit),
   ("thm:routes", ``RareRoute.sourceMass_total),
   ("thm:routes", ``RareRoute.BitLaw.literal_exit_expectation),
   ("thm:routes", ``RareRoute.BitLaw.uniform_bit_pushforward),
   ("thm:barrier", ``RareRoute.ladder_testing_bound),
   ("thm:barrier", ``RareRoute.displayed_exact_risk),
   ("thm:barrier", ``RareRoute.loci_lower_bound),
   ("thm:cf", ``RareRoute.MTree.fourSums_rareA),
   ("thm:cf", ``RareRoute.MTree.fourSums_rareB),
   ("thm:cf", ``RareRoute.MTree.fourSums_C),
   ("thm:cf", ``RareRoute.MTree.fourSums_side),
   ("thm:cf", ``RareRoute.Quartet.metricCF_route),
   ("thm:cf", ``RareRoute.Quartet.routed_left),
   ("thm:cf", ``RareRoute.Quartet.routed_right),
   ("thm:cf", ``RareRoute.MTree.fourSums_literal),
   ("thm:cf", ``RareRoute.Quartet.p_coordinate_lower),
   ("thm:cf", ``RareRoute.Quartet.q_coordinate_lower),
   ("thm:cf", ``RareRoute.Quartet.laws_distinct),
   ("thm:quartet", ``RareRoute.Quartet.rho_bounds),
   ("thm:quartet", ``RareRoute.Quartet.sample_bounds),
   ("thm:quartet", ``RareRoute.Quartet.sample_bounds_explicit),
   ("thm:quartet", ``RareRoute.Quartet.quartet_loci_lower),
   ("thm:quartet", ``RareRoute.Quartet.sufficient_loci),
   ("thm:quartet", ``RareRoute.Quartet.ladder_sufficient_loci),
   ("thm:pair", ``RareRoute.affinity_identity),
   ("thm:pair", ``RareRoute.iid_pair_bounds),
   ("thm:pair", ``RareRoute.pair_lower),
   ("thm:empirical", ``RareRoute.centered_second_moment),
   ("thm:empirical", ``RareRoute.frequency_variance),
   ("thm:empirical", ``RareRoute.empirical_risk),
   ("thm:classes", ``RareRoute.class_necessity),
   ("thm:classes", ``RareRoute.hellinger_triangle_sq),
   ("thm:classes", ``RareRoute.class_sufficiency),
   ("thm:classes", ``RareRoute.class_criterion),
   ("thm:dated", ``RareRoute.dated_risk),
   ("lem:triple", ``RareRoute.triple_survival),
   ("lem:triple", ``RareRoute.triple_half),
   ("lem:triple", ``RareRoute.cherry_background),
   ("thm:report", ``RareRoute.cherry_affinity),
   ("thm:report", ``RareRoute.noisy_separation),
   ("thm:report", ``RareRoute.noisy_risk)]

elab "#verify_rareroute" : command => do
  let env ← getEnv
  let included : List Name := [`RareRoute, `RareRoute.BitLaw, `RareRoute.Cherry, `RareRoute.Contraction, `RareRoute.Distances, `RareRoute.Graph, `RareRoute.Inference, `RareRoute.InferenceDefs, `RareRoute.Main, `RareRoute.Model, `RareRoute.Moments, `RareRoute.Quartet, `RareRoute.Reporting, `RareRoute.Routing, `RareRoute.Solution, `RareRoute.Survival, `RareRoute.Testing, `RareRoute.Trace, `RareRoute.Trees]
  let required : List Name := [`RareRouteChallenge.arc_rank_increases, `RareRouteChallenge.vertex_count, `RareRouteChallenge.arc_count, `RareRouteChallenge.leaf_count, `RareRouteChallenge.cyclomatic_count, `RareRouteChallenge.core_connected, `RareRouteChallenge.bridge_iff_pendant, `RareRouteChallenge.arc_clock_decreases, `RareRouteChallenge.terminalExit_eq_zero_iff, `RareRouteChallenge.full_contraction_is_emittedRaw, `RareRouteChallenge.nonrare_literal_contractions_agree, `RareRouteChallenge.rare_literal_contractions_distinct, `RareRouteChallenge.sourceMass_continue, `RareRouteChallenge.sourceMass_exit, `RareRouteChallenge.sourceMass_total, `RareRouteChallenge.literal_exit_expectation, `RareRouteChallenge.uniform_bit_pushforward, `RareRouteChallenge.ladder_testing_bound, `RareRouteChallenge.displayed_exact_risk, `RareRouteChallenge.loci_lower_bound, `RareRouteChallenge.fourSums_rareA, `RareRouteChallenge.fourSums_rareB, `RareRouteChallenge.fourSums_C, `RareRouteChallenge.fourSums_side, `RareRouteChallenge.metricCF_route, `RareRouteChallenge.routed_left, `RareRouteChallenge.routed_right, `RareRouteChallenge.fourSums_literal, `RareRouteChallenge.p_coordinate_lower, `RareRouteChallenge.q_coordinate_lower, `RareRouteChallenge.laws_distinct, `RareRouteChallenge.rho_bounds, `RareRouteChallenge.sample_bounds, `RareRouteChallenge.sample_bounds_explicit, `RareRouteChallenge.quartet_loci_lower, `RareRouteChallenge.sufficient_loci, `RareRouteChallenge.ladder_sufficient_loci, `RareRouteChallenge.affinity_identity, `RareRouteChallenge.iid_pair_bounds, `RareRouteChallenge.pair_lower, `RareRouteChallenge.centered_second_moment, `RareRouteChallenge.frequency_variance, `RareRouteChallenge.empirical_risk, `RareRouteChallenge.class_necessity, `RareRouteChallenge.hellinger_triangle_sq, `RareRouteChallenge.class_sufficiency, `RareRouteChallenge.class_criterion, `RareRouteChallenge.dated_risk, `RareRouteChallenge.triple_survival, `RareRouteChallenge.triple_half, `RareRouteChallenge.cherry_background, `RareRouteChallenge.cherry_affinity, `RareRouteChallenge.noisy_separation, `RareRouteChallenge.noisy_risk]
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

#verify_rareroute
