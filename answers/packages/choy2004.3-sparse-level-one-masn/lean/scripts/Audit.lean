module
public meta import Lean.Elab.Command
import all SparseMasn
import all SparseMasn.Active
import all SparseMasn.Agreement
import all SparseMasn.Ancestors
import all SparseMasn.Crossings
import all SparseMasn.Cycles
import all SparseMasn.Defs
import all SparseMasn.Descriptors
import all SparseMasn.Evaluation
import all SparseMasn.Frontier
import all SparseMasn.Galls
import all SparseMasn.Languages
import all SparseMasn.Main
import all SparseMasn.Overlap
import all SparseMasn.Paths
import all SparseMasn.Ranks
import all SparseMasn.Recursion
import all SparseMasn.Regions
import all SparseMasn.RegionsOfStates
import all SparseMasn.Representation
import all SparseMasn.Residues
import all SparseMasn.Restore
import all SparseMasn.Results
import all SparseMasn.Shortcut
import all SparseMasn.Size
import all SparseMasn.Solution
import all SparseMasn.Sparse
import all SparseMasn.Splits
import all SparseMasn.Statements
import all SparseMasn.Support
import all SparseMasn.Switch
import all SparseMasn.Tables
import all SparseMasn.Traces
import all SparseMasn.Weights
import all SparseMasn.Work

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
  [("lem:states", ``SparseMasn.grammar_exists),
   ("lem:score", ``SparseMasn.recurrence_exact),
   ("thm:sparse", ``SparseMasn.sparse_evaluation),
   ("thm:sparse", ``SparseMasn.height_bound),
   ("lem:galls", ``SparseMasn.strict_convention),
   ("lem:galls", ``SparseMasn.gall_structure),
   ("lem:states", ``SparseMasn.grammar_code),
   ("lem:seed", ``SparseMasn.seed_bound),
   ("lem:separator", ``SparseMasn.separator),
   ("lem:statesep", ``SparseMasn.state_bounds),
   ("lem:statesep", ``SparseMasn.boundary_rec),
   ("lem:shortcut", ``SparseMasn.shortcut_exact),
   ("lem:updates", ``SparseMasn.weight_zero),
   ("lem:updates", ``SparseMasn.weight_rec),
   ("lem:packed", ``SparseMasn.border_reads),
   ("lem:packed", ``SparseMasn.masked_consistent),
   ("lem:packed", ``SparseMasn.compressed_exact),
   ("lem:updates", ``SparseMasn.side_table),
   ("lem:updates", ``SparseMasn.query_eq),
   ("lem:updates", ``SparseMasn.fill_tables),
   ("lem:account", ``SparseMasn.evaluation_cost),
   ("lem:account", ``SparseMasn.scaled_cost),
   ("lem:account", ``SparseMasn.stride_limit),
   ("lem:account", ``SparseMasn.subquadratic_cost),
   ("thm:global", ``SparseMasn.subquadratic_agreement)]

meta def components : List (Name × String) :=
  [(``SparseMasn.Network.strict_blocks, "lem:galls"),
   (``SparseMasn.Network.Gall.unique, "lem:galls"),
   (``SparseMasn.Network.Gall.regular, "lem:galls"),
   (``SparseMasn.Network.ArmTarget.unique, "lem:galls"),
   (``SparseMasn.Network.ArmTarget.regular, "lem:galls"),
   (``SparseMasn.Network.gall_below, "lem:galls"),
   (``SparseMasn.Network.gall_at, "lem:galls"),
   (``SparseMasn.Network.Gall.route, "lem:galls"),
   (``SparseMasn.Network.Gall.target, "lem:galls"),
   (``SparseMasn.Network.Gall.in_arm, "lem:galls"),
   (``SparseMasn.Network.Gall.common, "lem:galls"),
   (``SparseMasn.Network.layer_bound, "lem:galls"),
   (``SparseMasn.Network.size_bound, "lem:galls"),
   (``SparseMasn.Network.depth_bound, "lem:galls"),
   (``SparseMasn.Network.Gall.rank_eq, "lem:galls"),
   (``SparseMasn.Network.owner_gall, "lem:galls"),
   (``SparseMasn.Network.represents, "lem:states"),
   (``SparseMasn.Network.moves_bounded, "lem:states"),
   (``SparseMasn.Network.joins_bounded, "lem:states"),
   (``SparseMasn.Network.area_self, "lem:states"),
   (``SparseMasn.Network.move_local, "lem:states"),
   (``SparseMasn.Network.join_local, "lem:states"),
   (``SparseMasn.reverse_bound, "lem:states"),
   (``SparseMasn.best_exists, "lem:score"),
   (``SparseMasn.Best.join, "lem:score"),
   (``SparseMasn.Best.mono, "lem:score"),
   (``SparseMasn.Best.le, "lem:score"),
   (``SparseMasn.Best.positive, "lem:score"),
   (``SparseMasn.Best.fixed, "lem:score"),
   (``SparseMasn.Accepts.positive, "lem:score"),
   (``SparseMasn.Accepts.view, "lem:score"),
   (``SparseMasn.Network.total_residues, "lem:seed"),
   (``SparseMasn.Network.sparse_seeds, "lem:seed"),
   (``SparseMasn.Network.nearby_bound, "lem:seed"),
   (``SparseMasn.Network.partition_exists, "lem:separator"),
   (``SparseMasn.Network.marks_cost, "lem:separator"),
   (``SparseMasn.Network.first_unique, "lem:separator"),
   (``SparseMasn.partition_linear, "lem:statesep"),
   (``SparseMasn.boundary_limit, "lem:statesep"),
   (``SparseMasn.local_limit, "lem:statesep"),
   (``SparseMasn.Side.exit, "lem:shortcut"),
   (``SparseMasn.Side.down, "lem:shortcut"),
   (``SparseMasn.weight_ge, "lem:shortcut"),
   (``SparseMasn.weight_pos, "lem:shortcut")]

elab "#audit_masn" : command => do
  let env ← getEnv
  let included : List Name := [`SparseMasn, `SparseMasn.Active, `SparseMasn.Agreement, `SparseMasn.Ancestors, `SparseMasn.Crossings, `SparseMasn.Cycles, `SparseMasn.Defs, `SparseMasn.Descriptors, `SparseMasn.Evaluation, `SparseMasn.Frontier, `SparseMasn.Galls, `SparseMasn.Languages, `SparseMasn.Main, `SparseMasn.Overlap, `SparseMasn.Paths, `SparseMasn.Ranks, `SparseMasn.Recursion, `SparseMasn.Regions, `SparseMasn.RegionsOfStates, `SparseMasn.Representation, `SparseMasn.Residues, `SparseMasn.Restore, `SparseMasn.Results, `SparseMasn.Shortcut, `SparseMasn.Size, `SparseMasn.Solution, `SparseMasn.Sparse, `SparseMasn.Splits, `SparseMasn.Statements, `SparseMasn.Support, `SparseMasn.Switch, `SparseMasn.Tables, `SparseMasn.Traces, `SparseMasn.Weights, `SparseMasn.Work]
  let required : List Name := [`SparseMasnChallenge.grammar_exists, `SparseMasnChallenge.recurrence_exact, `SparseMasnChallenge.sparse_evaluation, `SparseMasnChallenge.height_bound, `SparseMasnChallenge.strict_convention, `SparseMasnChallenge.gall_structure, `SparseMasnChallenge.grammar_code, `SparseMasnChallenge.seed_bound, `SparseMasnChallenge.separator, `SparseMasnChallenge.state_bounds, `SparseMasnChallenge.boundary_rec, `SparseMasnChallenge.shortcut_exact, `SparseMasnChallenge.weight_zero, `SparseMasnChallenge.weight_rec, `SparseMasnChallenge.border_reads, `SparseMasnChallenge.masked_consistent, `SparseMasnChallenge.compressed_exact, `SparseMasnChallenge.side_table, `SparseMasnChallenge.query_eq, `SparseMasnChallenge.fill_tables, `SparseMasnChallenge.evaluation_cost, `SparseMasnChallenge.scaled_cost, `SparseMasnChallenge.stride_limit, `SparseMasnChallenge.subquadratic_cost, `SparseMasnChallenge.subquadratic_agreement]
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
  let results := paperResults ++ components.map Prod.swap
  let targets : NameSet := results.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in results do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#audit_masn
