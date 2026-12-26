module

public meta import Lean.Elab.Command
import all OrdinalLCA
import all OrdinalLCA.ArcCount
import all OrdinalLCA.Base
import all OrdinalLCA.BlockDefs
import all OrdinalLCA.BlockGraph
import all OrdinalLCA.BlockLca
import all OrdinalLCA.BoundDefs
import all OrdinalLCA.Cell
import all OrdinalLCA.Compact
import all OrdinalLCA.Counts
import all OrdinalLCA.Defs
import all OrdinalLCA.Degrees
import all OrdinalLCA.Encode
import all OrdinalLCA.Entropy
import all OrdinalLCA.Extremal
import all OrdinalLCA.Finite
import all OrdinalLCA.Guards
import all OrdinalLCA.Indexed
import all OrdinalLCA.Labels
import all OrdinalLCA.Lower
import all OrdinalLCA.Main
import all OrdinalLCA.MatrixModel
import all OrdinalLCA.Normal
import all OrdinalLCA.Packing
import all OrdinalLCA.ProblemDefs
import all OrdinalLCA.Ranking
import all OrdinalLCA.Reach
import all OrdinalLCA.Restriction
import all OrdinalLCA.Routes
import all OrdinalLCA.TableDefs
import all OrdinalLCA.Upper
import all OrdinalLCA.Wiring
import all OrdinalLCA.Solution

/-! Kernel axiom audit. -/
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
  [("thm:main", ``OrdinalLCA.merge_mass),
   ("thm:main", ``OrdinalLCA.adjacent_interval_endpoint),
   ("thm:main", ``OrdinalLCA.guard_budget),
   ("thm:main", ``OrdinalLCA.native_normal_iff_guards),
   ("thm:main", ``OrdinalLCA.normal_sharp),
   ("thm:main", ``OrdinalLCA.binary_lower),
   ("thm:main", ``OrdinalLCA.binary_balance),
   ("thm:pack", ``OrdinalLCA.packing_costs),
   ("thm:pack", ``OrdinalLCA.ordinal_lower),
   ("thm:pack", ``OrdinalLCA.capped_guards),
   ("thm:compact", ``OrdinalLCA.small_network),
   ("thm:compact", ``OrdinalLCA.compact_network),
   ("thm:finite", ``OrdinalLCA.phylo_order),
   ("thm:finite", ``OrdinalLCA.finite_budget),
   ("thm:finite", ``OrdinalLCA.minimum_excess),
   ("thm:ext", ``OrdinalLCA.block_upper),
   ("thm:ext", ``OrdinalLCA.cost_entropy),
   ("thm:ext", ``OrdinalLCA.table_realizable),
   ("thm:ext", ``OrdinalLCA.table_lower),
   ("thm:ext", ``OrdinalLCA.support_upper),
   ("thm:ext", ``OrdinalLCA.support_lower),
   ("thm:ext", ``OrdinalLCA.scale_upper),
   ("thm:ext", ``OrdinalLCA.scale_lower)]

elab "audit_ordinal_lca" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required : List Name := [`OrdinalLCAChallenge.merge_mass, `OrdinalLCAChallenge.adjacent_interval_endpoint, `OrdinalLCAChallenge.guard_budget, `OrdinalLCAChallenge.native_normal_iff_guards, `OrdinalLCAChallenge.normal_sharp, `OrdinalLCAChallenge.binary_lower, `OrdinalLCAChallenge.binary_balance, `OrdinalLCAChallenge.packing_costs, `OrdinalLCAChallenge.ordinal_lower, `OrdinalLCAChallenge.capped_guards, `OrdinalLCAChallenge.compact_network, `OrdinalLCAChallenge.phylo_order, `OrdinalLCAChallenge.finite_budget, `OrdinalLCAChallenge.minimum_excess, `OrdinalLCAChallenge.block_upper, `OrdinalLCAChallenge.cost_entropy, `OrdinalLCAChallenge.table_realizable, `OrdinalLCAChallenge.table_lower, `OrdinalLCAChallenge.support_upper, `OrdinalLCAChallenge.support_lower, `OrdinalLCAChallenge.scale_upper, `OrdinalLCAChallenge.scale_lower]
  let mut checked : NameSet := {}
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`OrdinalLCA).isPrefixOf m && m != `OrdinalLCA.Challenge then
      for name in d.constNames do
        let axioms ← liftCoreM <| collectAxioms name
        checked := checked.insert name
        if axioms.any (!standard.contains ·) then
          bad := bad.push name
          logInfo m!"{name}: {axioms}"
  unless bad.isEmpty do
    throwError m!"Non-standard axioms in {bad}"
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
  logInfo m!"Checked {checked.size} declarations and all Solution targets"

audit_ordinal_lca
