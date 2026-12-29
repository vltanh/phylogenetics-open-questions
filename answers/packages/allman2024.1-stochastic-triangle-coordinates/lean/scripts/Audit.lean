module
public meta import Lean.Elab.Command
import all TriangleCoordinates
import all TriangleCoordinates.Algebra
import all TriangleCoordinates.Capacity
import all TriangleCoordinates.Defs
import all TriangleCoordinates.Descent
import all TriangleCoordinates.Domain
import all TriangleCoordinates.Example
import all TriangleCoordinates.Forest
import all TriangleCoordinates.Incidence
import all TriangleCoordinates.IncidenceDefs
import all TriangleCoordinates.Inverse
import all TriangleCoordinates.Main
import all TriangleCoordinates.Messages
import all TriangleCoordinates.Network
import all TriangleCoordinates.NetworkDefs
import all TriangleCoordinates.Normalization
import all TriangleCoordinates.PlanDefs
import all TriangleCoordinates.PolynomialTests
import all TriangleCoordinates.RootDefs
import all TriangleCoordinates.Sampling
import all TriangleCoordinates.Solution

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
  [("lem:algebra", ``TriangleCoordinates.delta_observe),
   ("lem:algebra", ``TriangleCoordinates.radius_eq),
   ("lem:algebra", ``TriangleCoordinates.U_observe),
   ("lem:algebra", ``TriangleCoordinates.V_observe),
   ("lem:algebra", ``TriangleCoordinates.W_observe),
   ("lem:algebra", ``TriangleCoordinates.P_observe),
   ("lem:algebra", ``TriangleCoordinates.H₁_observe),
   ("lem:algebra", ``TriangleCoordinates.H₂_observe),
   ("lem:algebra", ``TriangleCoordinates.W_split),
   ("lem:algebra", ``TriangleCoordinates.c_identity),
   ("lem:algebra", ``TriangleCoordinates.d_identity),
   ("lem:algebra", ``TriangleCoordinates.a_identity),
   ("lem:algebra", ``TriangleCoordinates.b_identity),
   ("lem:algebra", ``TriangleCoordinates.e_identity),
   ("lem:positive", ``TriangleCoordinates.positive_of_stochastic),
   ("lem:positive", ``TriangleCoordinates.regular_of_basic),
   ("lem:positive", ``TriangleCoordinates.allowed_of_feasible),
   ("lem:positive", ``TriangleCoordinates.observe_regular),
   ("lem:positive", ``TriangleCoordinates.observe_basic),
   ("lem:positive", ``TriangleCoordinates.radius_positive),
   ("lem:positive", ``TriangleCoordinates.radius_pos),
   ("lem:positive", ``TriangleCoordinates.observe_allowed),
   ("lem:positive", ``TriangleCoordinates.observe_feasible),
   ("lem:positive", ``TriangleCoordinates.recover_positive),
   ("lem:positive", ``TriangleCoordinates.recover_stochastic),
   ("lem:round", ``TriangleCoordinates.observe_a),
   ("lem:round", ``TriangleCoordinates.observe_b),
   ("lem:round", ``TriangleCoordinates.observe_e),
   ("lem:round", ``TriangleCoordinates.recover_complement),
   ("lem:round", ``TriangleCoordinates.recover_weight₁),
   ("lem:round", ``TriangleCoordinates.recover_weight₂),
   ("lem:round", ``TriangleCoordinates.recover_crossWeight),
   ("lem:round", ``TriangleCoordinates.observe_recover_allowed),
   ("lem:round", ``TriangleCoordinates.recover_observe_positive),
   ("lem:round", ``TriangleCoordinates.radius_recover_allowed),
   ("lem:round", ``TriangleCoordinates.observe_recover),
   ("lem:round", ``TriangleCoordinates.recover_observe),
   ("lem:round", ``TriangleCoordinates.radius_recover),
   ("thm:image", ``TriangleCoordinates.stochastic_image),
   ("thm:image", ``TriangleCoordinates.fibre_characterization),
   ("thm:image", ``TriangleCoordinates.recover_injective),
   ("thm:image", ``TriangleCoordinates.objective_values),
   ("lem:tests", ``TriangleCoordinates.feasible_interval),
   ("lem:tests", ``TriangleCoordinates.feasible_signs),
   ("lem:tests", ``TriangleCoordinates.degree_bounds),
   ("lem:tests", ``TriangleCoordinates.roots_bound),
   ("lem:tests", ``TriangleCoordinates.root_count),
   ("lem:tests", ``TriangleCoordinates.root_mem),
   ("lem:tests", ``TriangleCoordinates.root_tests),
   ("thm:sampling", ``TriangleCoordinates.neighbouring_cuts),
   ("thm:sampling", ``TriangleCoordinates.signs_in_cell),
   ("thm:sampling", ``TriangleCoordinates.finite_witness),
   ("thm:sampling", ``TriangleCoordinates.finite_image),
   ("prop:example", ``TriangleCoordinates.noninterval_example),
   ("prop:example", ``TriangleCoordinates.example_range),
   ("lem:normalize", ``TriangleCoordinates.gain_bounds),
   ("lem:normalize", ``TriangleCoordinates.normalized_positive),
   ("lem:normalize", ``TriangleCoordinates.anchor_entries),
   ("lem:normalize", ``TriangleCoordinates.normalized_obs),
   ("lem:normalize", ``TriangleCoordinates.normalized_unique),
   ("lem:normalize", ``TriangleCoordinates.scale_identity),
   ("lem:normalize", ``TriangleCoordinates.shift_admissible),
   ("lem:normalize", ``TriangleCoordinates.lift_admissible),
   ("prop:capacity", ``TriangleCoordinates.gain_formulas),
   ("prop:capacity", ``TriangleCoordinates.port_bound),
   ("prop:capacity", ``TriangleCoordinates.shared_example),
   ("thm:global", ``TriangleCoordinates.capacity_pos),
   ("thm:global", ``TriangleCoordinates.project_candidate),
   ("thm:global", ``TriangleCoordinates.project_accepts),
   ("thm:global", ``TriangleCoordinates.decode_project),
   ("thm:global", ``TriangleCoordinates.decode_valid),
   ("thm:global", ``TriangleCoordinates.project_decode),
   ("thm:global", ``TriangleCoordinates.shifts_decode),
   ("thm:global", ``TriangleCoordinates.network_image),
   ("thm:global", ``TriangleCoordinates.network_fibre),
   ("thm:global", ``TriangleCoordinates.network_dimension),
   ("lem:descent", ``TriangleCoordinates.join_onto),
   ("lem:descent", ``TriangleCoordinates.join_div),
   ("lem:descent", ``TriangleCoordinates.represent),
   ("lem:descent", ``TriangleCoordinates.replace_finite),
   ("lem:descent", ``TriangleCoordinates.network_descent),
   ("lem:descent", ``TriangleCoordinates.reduced_value),
   ("lem:descent", ``TriangleCoordinates.network_values),
   ("thm:network", ``TriangleCoordinates.ports_injective),
   ("thm:network", ``TriangleCoordinates.edge_scaling),
   ("thm:network", ``TriangleCoordinates.shared_factor),
   ("thm:network", ``TriangleCoordinates.other_edges),
   ("thm:network", ``TriangleCoordinates.factors_of_site),
   ("thm:network", ``TriangleCoordinates.network_search),
   ("thm:network", ``TriangleCoordinates.network_optimum),
   ("lem:message", ``TriangleCoordinates.message_exact),
   ("lem:message", ``TriangleCoordinates.passes_local),
   ("lem:message", ``TriangleCoordinates.passes_link),
   ("thm:forest", ``TriangleCoordinates.root_inside),
   ("thm:forest", ``TriangleCoordinates.endpoint_inside),
   ("thm:forest", ``TriangleCoordinates.fits_congr),
   ("thm:forest", ``TriangleCoordinates.combine),
   ("thm:forest", ``TriangleCoordinates.fits_join),
   ("thm:forest", ``TriangleCoordinates.fits_link),
   ("thm:forest", ``TriangleCoordinates.forest_extension),
   ("thm:forest", ``TriangleCoordinates.forest_fits),
   ("thm:forest", ``TriangleCoordinates.forest_search)]

elab "#verify_trianglecoordinates" : command => do
  let env ← getEnv
  let included : List Name := [`TriangleCoordinates, `TriangleCoordinates.Algebra, `TriangleCoordinates.Capacity, `TriangleCoordinates.Defs, `TriangleCoordinates.Descent, `TriangleCoordinates.Domain, `TriangleCoordinates.Example, `TriangleCoordinates.Forest, `TriangleCoordinates.Incidence, `TriangleCoordinates.IncidenceDefs, `TriangleCoordinates.Inverse, `TriangleCoordinates.Main, `TriangleCoordinates.Messages, `TriangleCoordinates.Network, `TriangleCoordinates.NetworkDefs, `TriangleCoordinates.Normalization, `TriangleCoordinates.PlanDefs, `TriangleCoordinates.PolynomialTests, `TriangleCoordinates.RootDefs, `TriangleCoordinates.Sampling, `TriangleCoordinates.Solution]
  let required : List Name := [`TriangleCoordinatesChallenge.delta_observe, `TriangleCoordinatesChallenge.radius_eq, `TriangleCoordinatesChallenge.U_observe, `TriangleCoordinatesChallenge.V_observe, `TriangleCoordinatesChallenge.W_observe, `TriangleCoordinatesChallenge.P_observe, `TriangleCoordinatesChallenge.H₁_observe, `TriangleCoordinatesChallenge.H₂_observe, `TriangleCoordinatesChallenge.W_split, `TriangleCoordinatesChallenge.c_identity, `TriangleCoordinatesChallenge.d_identity, `TriangleCoordinatesChallenge.a_identity, `TriangleCoordinatesChallenge.b_identity, `TriangleCoordinatesChallenge.e_identity, `TriangleCoordinatesChallenge.positive_of_stochastic, `TriangleCoordinatesChallenge.regular_of_basic, `TriangleCoordinatesChallenge.allowed_of_feasible, `TriangleCoordinatesChallenge.observe_regular, `TriangleCoordinatesChallenge.observe_basic, `TriangleCoordinatesChallenge.radius_positive, `TriangleCoordinatesChallenge.radius_pos, `TriangleCoordinatesChallenge.observe_allowed, `TriangleCoordinatesChallenge.observe_feasible, `TriangleCoordinatesChallenge.recover_positive, `TriangleCoordinatesChallenge.recover_stochastic, `TriangleCoordinatesChallenge.observe_a, `TriangleCoordinatesChallenge.observe_b, `TriangleCoordinatesChallenge.observe_e, `TriangleCoordinatesChallenge.recover_complement, `TriangleCoordinatesChallenge.recover_weight₁, `TriangleCoordinatesChallenge.recover_weight₂, `TriangleCoordinatesChallenge.recover_crossWeight, `TriangleCoordinatesChallenge.observe_recover_allowed, `TriangleCoordinatesChallenge.recover_observe_positive, `TriangleCoordinatesChallenge.radius_recover_allowed, `TriangleCoordinatesChallenge.observe_recover, `TriangleCoordinatesChallenge.recover_observe, `TriangleCoordinatesChallenge.radius_recover, `TriangleCoordinatesChallenge.stochastic_image, `TriangleCoordinatesChallenge.fibre_characterization, `TriangleCoordinatesChallenge.recover_injective, `TriangleCoordinatesChallenge.objective_values, `TriangleCoordinatesChallenge.feasible_interval, `TriangleCoordinatesChallenge.feasible_signs, `TriangleCoordinatesChallenge.degree_bounds, `TriangleCoordinatesChallenge.roots_bound, `TriangleCoordinatesChallenge.root_count, `TriangleCoordinatesChallenge.root_mem, `TriangleCoordinatesChallenge.root_tests, `TriangleCoordinatesChallenge.neighbouring_cuts, `TriangleCoordinatesChallenge.signs_in_cell, `TriangleCoordinatesChallenge.finite_witness, `TriangleCoordinatesChallenge.finite_image, `TriangleCoordinatesChallenge.noninterval_example, `TriangleCoordinatesChallenge.example_range, `TriangleCoordinatesChallenge.gain_bounds, `TriangleCoordinatesChallenge.normalized_positive, `TriangleCoordinatesChallenge.anchor_entries, `TriangleCoordinatesChallenge.normalized_obs, `TriangleCoordinatesChallenge.normalized_unique, `TriangleCoordinatesChallenge.scale_identity, `TriangleCoordinatesChallenge.shift_admissible, `TriangleCoordinatesChallenge.lift_admissible, `TriangleCoordinatesChallenge.gain_formulas, `TriangleCoordinatesChallenge.port_bound, `TriangleCoordinatesChallenge.shared_example, `TriangleCoordinatesChallenge.capacity_pos, `TriangleCoordinatesChallenge.project_candidate, `TriangleCoordinatesChallenge.project_accepts, `TriangleCoordinatesChallenge.decode_project, `TriangleCoordinatesChallenge.decode_valid, `TriangleCoordinatesChallenge.project_decode, `TriangleCoordinatesChallenge.shifts_decode, `TriangleCoordinatesChallenge.network_image, `TriangleCoordinatesChallenge.network_fibre, `TriangleCoordinatesChallenge.network_dimension, `TriangleCoordinatesChallenge.join_onto, `TriangleCoordinatesChallenge.join_div, `TriangleCoordinatesChallenge.represent, `TriangleCoordinatesChallenge.replace_finite, `TriangleCoordinatesChallenge.network_descent, `TriangleCoordinatesChallenge.reduced_value, `TriangleCoordinatesChallenge.network_values, `TriangleCoordinatesChallenge.ports_injective, `TriangleCoordinatesChallenge.edge_scaling, `TriangleCoordinatesChallenge.shared_factor, `TriangleCoordinatesChallenge.other_edges, `TriangleCoordinatesChallenge.factors_of_site, `TriangleCoordinatesChallenge.network_search, `TriangleCoordinatesChallenge.network_optimum, `TriangleCoordinatesChallenge.message_exact, `TriangleCoordinatesChallenge.passes_local, `TriangleCoordinatesChallenge.passes_link, `TriangleCoordinatesChallenge.root_inside, `TriangleCoordinatesChallenge.endpoint_inside, `TriangleCoordinatesChallenge.fits_congr, `TriangleCoordinatesChallenge.combine, `TriangleCoordinatesChallenge.fits_join, `TriangleCoordinatesChallenge.fits_link, `TriangleCoordinatesChallenge.forest_extension, `TriangleCoordinatesChallenge.forest_fits, `TriangleCoordinatesChallenge.forest_search]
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

#verify_trianglecoordinates
