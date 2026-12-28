module
public meta import Lean.Elab.Command
import all QuintetIdeals
import all QuintetIdeals.Charts
import all QuintetIdeals.Clear
import all QuintetIdeals.CommonDefs
import all QuintetIdeals.Defs
import all QuintetIdeals.Factor
import all QuintetIdeals.Graph
import all QuintetIdeals.GraphDefs
import all QuintetIdeals.Kernels
import all QuintetIdeals.Models
import all QuintetIdeals.Reverse0
import all QuintetIdeals.Reverse4
import all QuintetIdeals.Reverse5
import all QuintetIdeals.Rows
import all QuintetIdeals.Signs
import all QuintetIdeals.SignsDefs
import all QuintetIdeals.Transfer
import all QuintetIdeals.Union
import all QuintetIdeals.Solution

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
  [("thm:reduced", ``QuintetIdeals.pendant_root_reduced_kernel),
   ("thm:reduced", ``QuintetIdeals.hybrid_arc_root_reduced_kernel),
   ("thm:reduced", ``QuintetIdeals.next_arc_root_reduced_kernel),
   ("lem:reflection", ``QuintetIdeals.kernel_under_reflection),
   ("thm:affine", ``QuintetIdeals.affine_pendant),
   ("thm:affine", ``QuintetIdeals.affine_incoming),
   ("thm:affine", ``QuintetIdeals.affine_next),
   ("prop:common", ``QuintetIdeals.common_incoming),
   ("prop:common", ``QuintetIdeals.common_next),
   ("thm:union", ``QuintetIdeals.root_union),
   ("prop:syzygy", ``QuintetIdeals.shared_syzygy),
   ("lem:factor", ``QuintetIdeals.real_factorization),
   ("prop:intersection", ``QuintetIdeals.real_intersection),
   ("lem:sign", ``QuintetIdeals.signs0),
   ("lem:sign", ``QuintetIdeals.signs4),
   ("lem:sign", ``QuintetIdeals.signs5),
   ("prop:stochastic", ``QuintetIdeals.stochastic_table),
   ("prop:stochastic", ``QuintetIdeals.exterior_signs)]

elab "#verify_ideals" : command => do
  let env ← getEnv
  let included : List Name := [`QuintetIdeals, `QuintetIdeals.Charts, `QuintetIdeals.Clear, `QuintetIdeals.CommonDefs, `QuintetIdeals.Defs, `QuintetIdeals.Factor, `QuintetIdeals.Graph, `QuintetIdeals.GraphDefs, `QuintetIdeals.Kernels, `QuintetIdeals.Models, `QuintetIdeals.Reverse0, `QuintetIdeals.Reverse4, `QuintetIdeals.Reverse5, `QuintetIdeals.Rows, `QuintetIdeals.Signs, `QuintetIdeals.SignsDefs, `QuintetIdeals.Transfer, `QuintetIdeals.Union, `QuintetIdeals.Solution]
  let required : List Name := [`QuintetIdealsChallenge.pendant_root_reduced_kernel, `QuintetIdealsChallenge.hybrid_arc_root_reduced_kernel, `QuintetIdealsChallenge.next_arc_root_reduced_kernel, `QuintetIdealsChallenge.kernel_under_reflection, `QuintetIdealsChallenge.affine_pendant, `QuintetIdealsChallenge.affine_incoming, `QuintetIdealsChallenge.affine_next, `QuintetIdealsChallenge.common_incoming, `QuintetIdealsChallenge.common_next, `QuintetIdealsChallenge.root_union, `QuintetIdealsChallenge.shared_syzygy, `QuintetIdealsChallenge.real_factorization, `QuintetIdealsChallenge.real_intersection, `QuintetIdealsChallenge.signs0, `QuintetIdealsChallenge.signs4, `QuintetIdealsChallenge.signs5, `QuintetIdealsChallenge.stochastic_table, `QuintetIdealsChallenge.exterior_signs]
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

#verify_ideals
