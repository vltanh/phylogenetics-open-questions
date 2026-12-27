module
public meta import Lean.Elab.Command
import all BlockCover
import all BlockCover.Attach
import all BlockCover.Bits
import all BlockCover.Blocks
import all BlockCover.Branches
import all BlockCover.Bridge
import all BlockCover.Cherry
import all BlockCover.Classify
import all BlockCover.Clusters
import all BlockCover.Commute
import all BlockCover.Conflict
import all BlockCover.Core
import all BlockCover.Costs
import all BlockCover.Couple
import all BlockCover.Cycles
import all BlockCover.Defs
import all BlockCover.Detour
import all BlockCover.Display
import all BlockCover.Divide
import all BlockCover.Division
import all BlockCover.Double
import all BlockCover.Dual
import all BlockCover.Evaluate
import all BlockCover.Extract
import all BlockCover.Faces
import all BlockCover.Factor
import all BlockCover.Fill
import all BlockCover.Finiteness
import all BlockCover.Forms
import all BlockCover.Gall
import all BlockCover.GallCut
import all BlockCover.Gluing
import all BlockCover.Good
import all BlockCover.Graph
import all BlockCover.Joint
import all BlockCover.LayerValues
import all BlockCover.Levels
import all BlockCover.Lift
import all BlockCover.Locks
import all BlockCover.Loose
import all BlockCover.Main
import all BlockCover.Matches
import all BlockCover.Missing
import all BlockCover.Normalize
import all BlockCover.Packing
import all BlockCover.PairSchedule
import all BlockCover.Paired
import all BlockCover.Pairs
import all BlockCover.Parts
import all BlockCover.Pick
import all BlockCover.Pinned
import all BlockCover.Plug
import all BlockCover.Port
import all BlockCover.PortAction
import all BlockCover.Portfolio
import all BlockCover.Project
import all BlockCover.Projection
import all BlockCover.Prune
import all BlockCover.Regular
import all BlockCover.Rename
import all BlockCover.Requests
import all BlockCover.Reserve
import all BlockCover.Restrictions
import all BlockCover.Rows
import all BlockCover.Rules
import all BlockCover.Search
import all BlockCover.Separated
import all BlockCover.Separation
import all BlockCover.Sequence
import all BlockCover.Shapes
import all BlockCover.Sheets
import all BlockCover.Short
import all BlockCover.Simulate
import all BlockCover.Sockets
import all BlockCover.Solution
import all BlockCover.Splice
import all BlockCover.Survival
import all BlockCover.Table
import all BlockCover.Targets
import all BlockCover.ThreePlans
import all BlockCover.ThreeValues
import all BlockCover.Together
import all BlockCover.Transfer
import all BlockCover.Transport
import all BlockCover.TreeChild
import all BlockCover.TreeDisplay
import all BlockCover.Trees
import all BlockCover.TreesCommon
import all BlockCover.Trim
import all BlockCover.Triple
import all BlockCover.TwoPlans
import all BlockCover.TwoValues
import all BlockCover.Values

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
  [("lem:factor", ``BlockCover.factor_at_ports),
   ("thm:orchard", ``BlockCover.exact_survival_short_blocks),
   ("thm:orchard", ``BlockCover.incompatible_short_block_family),
   ("thm:orchard", ``BlockCover.exact_orchard_short_blocks),
   ("thm:tcs", ``BlockCover.binary_level_one_finite_tcs),
   ("thm:tcs", ``BlockCover.binary_level_one_tcs_obstruction),
   ("thm:tcs", ``BlockCover.binary_level_one_equal_finite_optima),
   ("lem:factor", ``BlockCover.factor_on_every_tree),
   ("thm:orchard", ``BlockCover.exact_nested_survival),
   ("thm:orchard", ``BlockCover.exact_nested_orchard),
   ("thm:orchard", ``BlockCover.exact_packed_family),
   ("thm:packing", ``BlockCover.exact_thick_diamond),
   ("thm:paired", ``BlockCover.exact_paired_fork),
   ("thm:paired", ``BlockCover.exact_paired_triangle),
   ("lem:factor", ``BlockCover.Network.Link.factor),
   ("lem:factor", ``BlockCover.Network.Link.tree_display),
   ("thm:orchard", ``BlockCover.Shape.values),
   ("thm:packing", ``BlockCover.Shape.layers),
   ("thm:tcs", ``BlockCover.bad_miss),
   ("thm:tcs", ``BlockCover.good_optimal)]

elab "#audit_covered" : command => do
  let env ← getEnv
  let included : List Name := [`BlockCover, `BlockCover.Attach, `BlockCover.Bits, `BlockCover.Blocks, `BlockCover.Branches, `BlockCover.Bridge, `BlockCover.Cherry, `BlockCover.Classify, `BlockCover.Clusters, `BlockCover.Commute, `BlockCover.Conflict, `BlockCover.Core, `BlockCover.Costs, `BlockCover.Couple, `BlockCover.Cycles, `BlockCover.Defs, `BlockCover.Detour, `BlockCover.Display, `BlockCover.Divide, `BlockCover.Division, `BlockCover.Double, `BlockCover.Dual, `BlockCover.Evaluate, `BlockCover.Extract, `BlockCover.Faces, `BlockCover.Factor, `BlockCover.Fill, `BlockCover.Finiteness, `BlockCover.Forms, `BlockCover.Gall, `BlockCover.GallCut, `BlockCover.Gluing, `BlockCover.Good, `BlockCover.Graph, `BlockCover.Joint, `BlockCover.LayerValues, `BlockCover.Levels, `BlockCover.Lift, `BlockCover.Locks, `BlockCover.Loose, `BlockCover.Main, `BlockCover.Matches, `BlockCover.Missing, `BlockCover.Normalize, `BlockCover.Packing, `BlockCover.PairSchedule, `BlockCover.Paired, `BlockCover.Pairs, `BlockCover.Parts, `BlockCover.Pick, `BlockCover.Pinned, `BlockCover.Plug, `BlockCover.Port, `BlockCover.PortAction, `BlockCover.Portfolio, `BlockCover.Project, `BlockCover.Projection, `BlockCover.Prune, `BlockCover.Regular, `BlockCover.Rename, `BlockCover.Requests, `BlockCover.Reserve, `BlockCover.Restrictions, `BlockCover.Rows, `BlockCover.Rules, `BlockCover.Search, `BlockCover.Separated, `BlockCover.Separation, `BlockCover.Sequence, `BlockCover.Shapes, `BlockCover.Sheets, `BlockCover.Short, `BlockCover.Simulate, `BlockCover.Sockets, `BlockCover.Solution, `BlockCover.Splice, `BlockCover.Survival, `BlockCover.Table, `BlockCover.Targets, `BlockCover.ThreePlans, `BlockCover.ThreeValues, `BlockCover.Together, `BlockCover.Transfer, `BlockCover.Transport, `BlockCover.TreeChild, `BlockCover.TreeDisplay, `BlockCover.Trees, `BlockCover.TreesCommon, `BlockCover.Trim, `BlockCover.Triple, `BlockCover.TwoPlans, `BlockCover.TwoValues, `BlockCover.Values]
  let required : List Name := [`BlockCoverChallenge.factor_at_ports, `BlockCoverChallenge.exact_survival_short_blocks, `BlockCoverChallenge.incompatible_short_block_family, `BlockCoverChallenge.exact_orchard_short_blocks, `BlockCoverChallenge.binary_level_one_finite_tcs, `BlockCoverChallenge.binary_level_one_tcs_obstruction, `BlockCoverChallenge.binary_level_one_equal_finite_optima, `BlockCoverChallenge.factor_on_every_tree, `BlockCoverChallenge.exact_nested_survival, `BlockCoverChallenge.exact_nested_orchard, `BlockCoverChallenge.exact_packed_family, `BlockCoverChallenge.exact_thick_diamond, `BlockCoverChallenge.exact_paired_fork, `BlockCoverChallenge.exact_paired_triangle]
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

#audit_covered
