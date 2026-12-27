module
public meta import Lean.Elab.Command
import all OrderedDisplays
import all OrderedDisplays.Contrasts
import all OrderedDisplays.Observed
import all OrderedDisplays.RecoverPairs
import all OrderedDisplays.ThreeSites
import all OrderedDisplays.Colors
import all OrderedDisplays.Connectivity
import all OrderedDisplays.Cylinder
import all OrderedDisplays.Decode
import all OrderedDisplays.Defs
import all OrderedDisplays.Folding
import all OrderedDisplays.Hidden
import all OrderedDisplays.Independent
import all OrderedDisplays.Marker
import all OrderedDisplays.Matching
import all OrderedDisplays.Meetings
import all OrderedDisplays.Model
import all OrderedDisplays.Moments
import all OrderedDisplays.MutationModel
import all OrderedDisplays.NetworkModel
import all OrderedDisplays.NetworkRecovery
import all OrderedDisplays.Observation
import all OrderedDisplays.Process
import all OrderedDisplays.QuartetModel
import all OrderedDisplays.Quartets
import all OrderedDisplays.Reconstruction
import all OrderedDisplays.Registry
import all OrderedDisplays.Routes
import all OrderedDisplays.S10
import all OrderedDisplays.Shape
import all OrderedDisplays.Signals
import all OrderedDisplays.Signs
import all OrderedDisplays.Sites
import all OrderedDisplays.Skeleton
import all OrderedDisplays.Solution
import all OrderedDisplays.Spectrum
import all OrderedDisplays.Tensor
import all OrderedDisplays.Transfer
import all OrderedDisplays.Triangle
import all OrderedDisplays.TriangleModel
import all OrderedDisplays.Window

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
  [("lem:spectrum", ``OrderedDisplays.smallest_exponential_base),
   ("thm:pair", ``OrderedDisplays.finite_hierarchy_reconstruction),
   ("thm:det", ``OrderedDisplays.figure_S10_lag_separation),
   ("prop:rank", ``OrderedDisplays.deconvolve_pair_law),
   ("lem:binary", ``OrderedDisplays.binary_stationary),
   ("lem:binary", ``OrderedDisplays.binary_invertible),
   ("lem:binary", ``OrderedDisplays.experiment_properties),
   ("lem:binary", ``OrderedDisplays.experiment_size),
   ("thm:pair", ``OrderedDisplays.two_lags),
   ("prop:one", ``OrderedDisplays.lag_one_collision),
   ("thm:emissions", ``OrderedDisplays.Chain.emission_lift),
   ("thm:site", ``OrderedDisplays.site_reconstruction),
   ("thm:site", ``OrderedDisplays.bounded_site_reconstruction),
   ("lem:tripod", ``OrderedDisplays.Quartet.Tripod.distinct),
   ("prop:rank", ``OrderedDisplays.Quartet.Tripod.left_inverse),
   ("prop:rank", ``OrderedDisplays.Quartet.Tripod.pair_formula),
   ("prop:rank", ``OrderedDisplays.Quartet.Tripod.pair_separation),
   ("thm:figure", ``OrderedDisplays.Quartet.Tripod.figure_sites),
   ("thm:skeleton", ``OrderedDisplays.Network.intrinsic_skeleton),
   ("thm:skeleton", ``OrderedDisplays.Network.skeleton_reconstruction),
   ("thm:network", ``OrderedDisplays.Network.Net.ordered_network),
   ("cor:sites", ``OrderedDisplays.Network.Net.network_sites),
   ("thm:marker", ``OrderedDisplays.Network.Net.symmetric_network_sites),
   ("thm:marker", ``OrderedDisplays.Network.Net.unknown_marker),
   ("prop:tie", ``OrderedDisplays.Network.Triangle.different_child),
   ("prop:tie", ``OrderedDisplays.Network.Triangle.same_view),
   ("prop:tie", ``OrderedDisplays.Network.Triangle.tied_paths),
   ("prop:tie", ``OrderedDisplays.Network.Triangle.same_ordered_law),
   ("thm:sharp", ``OrderedDisplays.Quartet.Tripod.sharp_separation),
   ("thm:sharp", ``OrderedDisplays.Quartet.Tripod.sharp_collision),
   ("prop:error", ``OrderedDisplays.Quartet.Tripod.determinant_error)]

elab "#audit_displays" : command => do
  let env ← getEnv
  let included : List Name := [`OrderedDisplays, `OrderedDisplays.Colors, `OrderedDisplays.Connectivity, `OrderedDisplays.Cylinder, `OrderedDisplays.Decode, `OrderedDisplays.Defs, `OrderedDisplays.Folding, `OrderedDisplays.Hidden, `OrderedDisplays.Independent, `OrderedDisplays.Marker, `OrderedDisplays.Matching, `OrderedDisplays.Meetings, `OrderedDisplays.Model, `OrderedDisplays.Moments, `OrderedDisplays.MutationModel, `OrderedDisplays.NetworkModel, `OrderedDisplays.NetworkRecovery, `OrderedDisplays.Observation, `OrderedDisplays.Process, `OrderedDisplays.QuartetModel, `OrderedDisplays.Quartets, `OrderedDisplays.Reconstruction, `OrderedDisplays.Registry, `OrderedDisplays.Routes, `OrderedDisplays.S10, `OrderedDisplays.Shape, `OrderedDisplays.Signals, `OrderedDisplays.Signs, `OrderedDisplays.Sites, `OrderedDisplays.Skeleton, `OrderedDisplays.Solution, `OrderedDisplays.Spectrum, `OrderedDisplays.Tensor, `OrderedDisplays.Transfer, `OrderedDisplays.Triangle, `OrderedDisplays.TriangleModel, `OrderedDisplays.Window, `OrderedDisplays.Contrasts, `OrderedDisplays.Observed, `OrderedDisplays.RecoverPairs, `OrderedDisplays.ThreeSites]
  let required : List Name := [`OrderedDisplaysChallenge.smallest_exponential_base, `OrderedDisplaysChallenge.finite_hierarchy_reconstruction, `OrderedDisplaysChallenge.figure_S10_lag_separation, `OrderedDisplaysChallenge.deconvolve_pair_law, `OrderedDisplaysChallenge.binary_stationary, `OrderedDisplaysChallenge.binary_invertible, `OrderedDisplaysChallenge.experiment_properties, `OrderedDisplaysChallenge.experiment_size, `OrderedDisplaysChallenge.two_lags, `OrderedDisplaysChallenge.lag_one_collision, `OrderedDisplaysChallenge.emission_lift, `OrderedDisplaysChallenge.site_reconstruction, `OrderedDisplaysChallenge.bounded_site_reconstruction, `OrderedDisplaysChallenge.distinct, `OrderedDisplaysChallenge.left_inverse, `OrderedDisplaysChallenge.pair_formula, `OrderedDisplaysChallenge.pair_separation, `OrderedDisplaysChallenge.figure_sites, `OrderedDisplaysChallenge.intrinsic_skeleton, `OrderedDisplaysChallenge.skeleton_reconstruction, `OrderedDisplaysChallenge.ordered_network, `OrderedDisplaysChallenge.network_sites, `OrderedDisplaysChallenge.symmetric_network_sites, `OrderedDisplaysChallenge.unknown_marker, `OrderedDisplaysChallenge.different_child, `OrderedDisplaysChallenge.same_view, `OrderedDisplaysChallenge.tied_paths, `OrderedDisplaysChallenge.same_ordered_law, `OrderedDisplaysChallenge.sharp_separation, `OrderedDisplaysChallenge.sharp_collision, `OrderedDisplaysChallenge.determinant_error]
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

#audit_displays
