module
public meta import Lean.Elab.Command
import all DominantTaxa
import all DominantTaxa.Adaptive
import all DominantTaxa.Anchors
import all DominantTaxa.Barrier
import all DominantTaxa.Block
import all DominantTaxa.Bound
import all DominantTaxa.Bridge
import all DominantTaxa.Carrier
import all DominantTaxa.Clean
import all DominantTaxa.Color
import all DominantTaxa.Comparison
import all DominantTaxa.Contract
import all DominantTaxa.Cut
import all DominantTaxa.Defs
import all DominantTaxa.Exchange
import all DominantTaxa.Factors
import all DominantTaxa.Gall
import all DominantTaxa.Graft
import all DominantTaxa.Graph
import all DominantTaxa.Greedy
import all DominantTaxa.Hierarchy
import all DominantTaxa.Labels
import all DominantTaxa.LayoutDefs
import all DominantTaxa.Lift
import all DominantTaxa.Marks
import all DominantTaxa.Nested
import all DominantTaxa.Normalize
import all DominantTaxa.Offset
import all DominantTaxa.Outgroups
import all DominantTaxa.Pieces
import all DominantTaxa.Prune
import all DominantTaxa.Rename
import all DominantTaxa.Restore
import all DominantTaxa.Results
import all DominantTaxa.Solution
import all DominantTaxa.Spine
import all DominantTaxa.Splice
import all DominantTaxa.Thin
import all DominantTaxa.Three
import all DominantTaxa.Wing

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
  [("fac", ``DominantTaxa.factor_iff),
   ("alg", ``DominantTaxa.small_obstruction),
   ("bar", ``DominantTaxa.unbounded_at_one),
   ("small", ``DominantTaxa.three_taxa),
   ("small", ``DominantTaxa.outgroup_bound),
   ("choice", ``DominantTaxa.factor_step),
   ("choice", ``DominantTaxa.greedy_width),
   ("adaptive", ``DominantTaxa.recursive_obstruction),
   ("adaptive", ``DominantTaxa.static_width),
   ("adaptive", ``DominantTaxa.irreducible_width),
   ("clean", ``DominantTaxa.clean_rep),
   ("clean", ``DominantTaxa.clean_support),
   ("chains", ``DominantTaxa.follow_three),
   ("chains", ``DominantTaxa.branching_sn),
   ("restore", ``DominantTaxa.insertion_rows),
   ("restore", ``DominantTaxa.restore_fit),
   ("restore", ``DominantTaxa.ordered_collision),
   ("restore", ``DominantTaxa.suppress_member),
   ("anchor", ``DominantTaxa.first_bottom),
   ("anchor", ``DominantTaxa.position_test)]

elab "#verify_dominanttaxa" : command => do
  let env ← getEnv
  let included : List Name := [`DominantTaxa,
    `DominantTaxa.Adaptive,
    `DominantTaxa.Anchors,
    `DominantTaxa.Barrier,
    `DominantTaxa.Block,
    `DominantTaxa.Bound,
    `DominantTaxa.Bridge,
    `DominantTaxa.Carrier,
    `DominantTaxa.Clean,
    `DominantTaxa.Color,
    `DominantTaxa.Comparison,
    `DominantTaxa.Contract,
    `DominantTaxa.Cut,
    `DominantTaxa.Defs,
    `DominantTaxa.Exchange,
    `DominantTaxa.Factors,
    `DominantTaxa.Gall,
    `DominantTaxa.Graft,
    `DominantTaxa.Graph,
    `DominantTaxa.Greedy,
    `DominantTaxa.Hierarchy,
    `DominantTaxa.Labels,
    `DominantTaxa.LayoutDefs,
    `DominantTaxa.Lift,
    `DominantTaxa.Marks,
    `DominantTaxa.Nested,
    `DominantTaxa.Normalize,
    `DominantTaxa.Offset,
    `DominantTaxa.Outgroups,
    `DominantTaxa.Pieces,
    `DominantTaxa.Prune,
    `DominantTaxa.Rename,
    `DominantTaxa.Restore,
    `DominantTaxa.Results,
    `DominantTaxa.Solution,
    `DominantTaxa.Spine,
    `DominantTaxa.Splice,
    `DominantTaxa.Thin,
    `DominantTaxa.Three,
    `DominantTaxa.Wing]
  let required : List Name := [`DominantTaxaChallenge.factor_iff,
    `DominantTaxaChallenge.small_obstruction,
    `DominantTaxaChallenge.unbounded_at_one,
    `DominantTaxaChallenge.three_taxa,
    `DominantTaxaChallenge.outgroup_bound,
    `DominantTaxaChallenge.factor_step,
    `DominantTaxaChallenge.greedy_width,
    `DominantTaxaChallenge.recursive_obstruction,
    `DominantTaxaChallenge.static_width,
    `DominantTaxaChallenge.irreducible_width,
    `DominantTaxaChallenge.clean_rep,
    `DominantTaxaChallenge.clean_support,
    `DominantTaxaChallenge.follow_three,
    `DominantTaxaChallenge.branching_sn,
    `DominantTaxaChallenge.insertion_rows,
    `DominantTaxaChallenge.restore_fit,
    `DominantTaxaChallenge.ordered_collision,
    `DominantTaxaChallenge.suppress_member,
    `DominantTaxaChallenge.first_bottom,
    `DominantTaxaChallenge.position_test]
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

#verify_dominanttaxa
