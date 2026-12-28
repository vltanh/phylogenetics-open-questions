module
public meta import Lean.Elab.Command
import all RootBlobImage
import all RootBlobImage.BranchDefs
import all RootBlobImage.BranchImage
import all RootBlobImage.Channels
import all RootBlobImage.Continuous
import all RootBlobImage.ContinuousDefs
import all RootBlobImage.ContinuousLift
import all RootBlobImage.CutGraph
import all RootBlobImage.CutGraphDefs
import all RootBlobImage.Defs
import all RootBlobImage.Graph
import all RootBlobImage.GraphDefs
import all RootBlobImage.Lift
import all RootBlobImage.Main
import all RootBlobImage.OpenDefs
import all RootBlobImage.OpenLift
import all RootBlobImage.PathDefs
import all RootBlobImage.Paths
import all RootBlobImage.PortDefs
import all RootBlobImage.Ports
import all RootBlobImage.Quartet
import all RootBlobImage.ResponseDefs
import all RootBlobImage.RouteImage
import all RootBlobImage.RouteLift
import all RootBlobImage.RouteRate
import all RootBlobImage.RouteRateDefs
import all RootBlobImage.Semidirected
import all RootBlobImage.SemidirectedDefs
import all RootBlobImage.Series
import all RootBlobImage.Solution
import all RootBlobImage.StepDefs
import all RootBlobImage.StepImage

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
  [("lem:graph", ``RootBlobImage.root_reachability_iff),
   ("lem:graph", ``RootBlobImage.center_is_arbitrary),
   ("lem:graph", ``RootBlobImage.network_depends_only_on_center),
   ("lem:graph", ``RootBlobImage.network_reduction),
   ("lem:positive", ``RootBlobImage.kernel_sum),
   ("lem:positive", ``RootBlobImage.mul_strict),
   ("lem:positive", ``RootBlobImage.semi_effective_strict),
   ("lem:lift", ``RootBlobImage.lift_valid),
   ("lem:lift", ``RootBlobImage.lift_effective),
   ("lem:recover", ``RootBlobImage.scalar_ratio),
   ("lem:recover", ``RootBlobImage.internal_unique),
   ("thm:stochastic", ``RootBlobImage.semi_effective_image_iff),
   ("thm:stochastic", ``RootBlobImage.semi_quartet_image_iff),
   ("thm:stochastic", ``RootBlobImage.jc_all_realized),
   ("lem:variance", ``RootBlobImage.semi_effective_rate_strict),
   ("lem:ratelift", ``RootBlobImage.rateLift_valid),
   ("lem:ratelift", ``RootBlobImage.rateLift_compatible),
   ("lem:ratelift", ``RootBlobImage.rateLift_effective),
   ("thm:ctmc", ``RootBlobImage.semi_continuous_image_iff),
   ("thm:ctmc", ``RootBlobImage.semi_continuous_quartet_image_iff),
   ("cor:examples", ``RootBlobImage.boundary_admissible),
   ("cor:examples", ``RootBlobImage.boundary_not_product),
   ("cor:examples", ``RootBlobImage.semi_boundary_not_network),
   ("cor:examples", ``RootBlobImage.continuous_boundary_strict),
   ("cor:examples", ``RootBlobImage.continuous_boundary_valid),
   ("cor:examples", ``RootBlobImage.semi_continuous_boundary_not_network),
   ("lem:paths", ``RootBlobImage.path_coefficient_gap),
   ("lem:paths", ``RootBlobImage.path_mixture_factor),
   ("lem:paths", ``RootBlobImage.path_lift),
   ("lem:paths", ``RootBlobImage.jc_path_lift),
   ("lem:paths", ``RootBlobImage.jc_marginal),
   ("lem:paths", ``RootBlobImage.jc_glue),
   ("lem:ports", ``RootBlobImage.port_orientation),
   ("lem:ports", ``RootBlobImage.switching_tree),
   ("lem:tree", ``RootBlobImage.graph_tree),
   ("lem:tree", ``RootBlobImage.graph_paths),
   ("lem:series", ``RootBlobImage.transition_product),
   ("lem:series", ``RootBlobImage.serial_product),
   ("lem:series", ``RootBlobImage.collapse),
   ("lem:series", ``RootBlobImage.mean_strict),
   ("thm:routes", ``RootBlobImage.combined_strict),
   ("thm:routes", ``RootBlobImage.serial_uniform),
   ("thm:routes", ``RootBlobImage.route_image),
   ("thm:routes", ``RootBlobImage.response_image),
   ("thm:routes", ``RootBlobImage.jc_suppression),
   ("thm:graph", ``RootBlobImage.graph_image),
   ("thm:graph", ``RootBlobImage.graph_jc),
   ("lem:gap", ``RootBlobImage.gap_identity),
   ("lem:gap", ``RootBlobImage.gap_condition),
   ("thm:k2paths", ``RootBlobImage.k2_face_lift),
   ("thm:k2paths", ``RootBlobImage.k2_open_lift),
   ("thm:k2paths", ``RootBlobImage.k2_route_image),
   ("thm:k3", ``RootBlobImage.k3_rate_image_iff),
   ("thm:binary", ``RootBlobImage.k3_binary_image),
   ("thm:open", ``RootBlobImage.joint_factor),
   ("thm:open", ``RootBlobImage.refresh_open),
   ("thm:open", ``RootBlobImage.refresh_balance),
   ("thm:open", ``RootBlobImage.refresh_product),
   ("thm:open", ``RootBlobImage.equivariant_lift),
   ("thm:open", ``RootBlobImage.fork_joint),
   ("lem:alternate", ``RootBlobImage.step_obstruction),
   ("lem:alternate", ``RootBlobImage.step_factor),
   ("lem:alternate", ``RootBlobImage.step_quartet_exclusion)]

elab "#verify_rootblobimage" : command => do
  let env ← getEnv
  let included : List Name := [`RootBlobImage, `RootBlobImage.BranchDefs, `RootBlobImage.BranchImage, `RootBlobImage.Channels, `RootBlobImage.Continuous, `RootBlobImage.ContinuousDefs, `RootBlobImage.ContinuousLift, `RootBlobImage.CutGraph, `RootBlobImage.CutGraphDefs, `RootBlobImage.Defs, `RootBlobImage.Graph, `RootBlobImage.GraphDefs, `RootBlobImage.Lift, `RootBlobImage.Main, `RootBlobImage.OpenDefs, `RootBlobImage.OpenLift, `RootBlobImage.PathDefs, `RootBlobImage.Paths, `RootBlobImage.PortDefs, `RootBlobImage.Ports, `RootBlobImage.Quartet, `RootBlobImage.ResponseDefs, `RootBlobImage.RouteImage, `RootBlobImage.RouteLift, `RootBlobImage.RouteRate, `RootBlobImage.RouteRateDefs, `RootBlobImage.Semidirected, `RootBlobImage.SemidirectedDefs, `RootBlobImage.Series, `RootBlobImage.Solution, `RootBlobImage.StepDefs, `RootBlobImage.StepImage]
  let required : List Name := [`RootBlobImageChallenge.root_reachability_iff, `RootBlobImageChallenge.center_is_arbitrary, `RootBlobImageChallenge.network_depends_only_on_center, `RootBlobImageChallenge.network_reduction, `RootBlobImageChallenge.kernel_sum, `RootBlobImageChallenge.mul_strict, `RootBlobImageChallenge.semi_effective_strict, `RootBlobImageChallenge.lift_valid, `RootBlobImageChallenge.lift_effective, `RootBlobImageChallenge.scalar_ratio, `RootBlobImageChallenge.internal_unique, `RootBlobImageChallenge.semi_effective_image_iff, `RootBlobImageChallenge.semi_quartet_image_iff, `RootBlobImageChallenge.jc_all_realized, `RootBlobImageChallenge.semi_effective_rate_strict, `RootBlobImageChallenge.rateLift_valid, `RootBlobImageChallenge.rateLift_compatible, `RootBlobImageChallenge.rateLift_effective, `RootBlobImageChallenge.semi_continuous_image_iff, `RootBlobImageChallenge.semi_continuous_quartet_image_iff, `RootBlobImageChallenge.boundary_admissible, `RootBlobImageChallenge.boundary_not_product, `RootBlobImageChallenge.semi_boundary_not_network, `RootBlobImageChallenge.continuous_boundary_strict, `RootBlobImageChallenge.continuous_boundary_valid, `RootBlobImageChallenge.semi_continuous_boundary_not_network, `RootBlobImageChallenge.path_coefficient_gap, `RootBlobImageChallenge.path_mixture_factor, `RootBlobImageChallenge.path_lift, `RootBlobImageChallenge.jc_path_lift, `RootBlobImageChallenge.jc_marginal, `RootBlobImageChallenge.jc_glue, `RootBlobImageChallenge.port_orientation, `RootBlobImageChallenge.switching_tree, `RootBlobImageChallenge.graph_tree, `RootBlobImageChallenge.graph_paths, `RootBlobImageChallenge.transition_product, `RootBlobImageChallenge.serial_product, `RootBlobImageChallenge.collapse, `RootBlobImageChallenge.mean_strict, `RootBlobImageChallenge.combined_strict, `RootBlobImageChallenge.serial_uniform, `RootBlobImageChallenge.route_image, `RootBlobImageChallenge.response_image, `RootBlobImageChallenge.jc_suppression, `RootBlobImageChallenge.graph_image, `RootBlobImageChallenge.graph_jc, `RootBlobImageChallenge.gap_identity, `RootBlobImageChallenge.gap_condition, `RootBlobImageChallenge.k2_face_lift, `RootBlobImageChallenge.k2_open_lift, `RootBlobImageChallenge.k2_route_image, `RootBlobImageChallenge.k3_rate_image_iff, `RootBlobImageChallenge.k3_binary_image, `RootBlobImageChallenge.joint_factor, `RootBlobImageChallenge.refresh_open, `RootBlobImageChallenge.refresh_balance, `RootBlobImageChallenge.refresh_product, `RootBlobImageChallenge.equivariant_lift, `RootBlobImageChallenge.fork_joint, `RootBlobImageChallenge.step_obstruction, `RootBlobImageChallenge.step_factor, `RootBlobImageChallenge.step_quartet_exclusion]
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

#verify_rootblobimage
