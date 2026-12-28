module
public meta import Lean.Elab.Command
import all GeodesicSharing.Bits
import all GeodesicSharing.Blocks
import all GeodesicSharing.Branches
import all GeodesicSharing.Colors
import all GeodesicSharing.Common
import all GeodesicSharing.Compress
import all GeodesicSharing.Cross
import all GeodesicSharing.Defs
import all GeodesicSharing.Exterior
import all GeodesicSharing.Flip
import all GeodesicSharing.Gates
import all GeodesicSharing.Geo
import all GeodesicSharing.Glue
import all GeodesicSharing.Grow
import all GeodesicSharing.Hierarchy
import all GeodesicSharing.Incidence
import all GeodesicSharing.Load
import all GeodesicSharing.Marks
import all GeodesicSharing.Minimum
import all GeodesicSharing.Move
import all GeodesicSharing.Names
import all GeodesicSharing.Octahedron
import all GeodesicSharing.Overlap
import all GeodesicSharing.Pairing
import all GeodesicSharing.Pieces
import all GeodesicSharing.Potentials
import all GeodesicSharing.Quartet
import all GeodesicSharing.Results
import all GeodesicSharing.Rings
import all GeodesicSharing.Rooted
import all GeodesicSharing.Segment
import all GeodesicSharing.Skeleton
import all GeodesicSharing.Template
import all GeodesicSharing.Trace
import all GeodesicSharing.Triangle
import all GeodesicSharing.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`GeodesicSharing.Bits, `GeodesicSharing.Blocks, `GeodesicSharing.Branches, `GeodesicSharing.Colors, `GeodesicSharing.Common, `GeodesicSharing.Compress, `GeodesicSharing.Cross, `GeodesicSharing.Defs, `GeodesicSharing.Exterior, `GeodesicSharing.Flip, `GeodesicSharing.Gates, `GeodesicSharing.Geo, `GeodesicSharing.Glue, `GeodesicSharing.Grow, `GeodesicSharing.Hierarchy, `GeodesicSharing.Incidence, `GeodesicSharing.Load, `GeodesicSharing.Marks, `GeodesicSharing.Minimum, `GeodesicSharing.Move, `GeodesicSharing.Names, `GeodesicSharing.Octahedron, `GeodesicSharing.Overlap, `GeodesicSharing.Pairing, `GeodesicSharing.Pieces, `GeodesicSharing.Potentials, `GeodesicSharing.Quartet, `GeodesicSharing.Results, `GeodesicSharing.Rings, `GeodesicSharing.Rooted, `GeodesicSharing.Segment, `GeodesicSharing.Skeleton, `GeodesicSharing.Template, `GeodesicSharing.Trace, `GeodesicSharing.Triangle, `GeodesicSharing.Solution]
  let required : List Name := [`GeodesicSharingChallenge.decompose, `GeodesicSharingChallenge.host_decompose, `GeodesicSharingChallenge.median_survives, `GeodesicSharingChallenge.surviving_dist, `GeodesicSharingChallenge.two_routes, `GeodesicSharingChallenge.common_pair, `GeodesicSharingChallenge.rooted_routes, `GeodesicSharingChallenge.skeleton_optimum, `GeodesicSharingChallenge.local_size, `GeodesicSharingChallenge.star_hierarchy, `GeodesicSharingChallenge.load_lower, `GeodesicSharingChallenge.triangle_optimum, `GeodesicSharingChallenge.octahedron, `GeodesicSharingChallenge.extended_optimum]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  for name in required do
    unless env.contains name do
      throwError "Solution declaration missing"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for name in required do
    unless checked.contains name do
      throwError "Solution declaration bypassed the library axiom check"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_pr
