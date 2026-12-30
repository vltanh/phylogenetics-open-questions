module
public meta import Lean.Elab.Command
import all SimpleTriplets
import all SimpleTriplets.Bridge
import all SimpleTriplets.Cardinality
import all SimpleTriplets.CellDefs
import all SimpleTriplets.Core
import all SimpleTriplets.CutDefs
import all SimpleTriplets.Cuts
import all SimpleTriplets.Defs
import all SimpleTriplets.Degrees
import all SimpleTriplets.Distance
import all SimpleTriplets.LinkDefs
import all SimpleTriplets.Links
import all SimpleTriplets.Local
import all SimpleTriplets.LocalDefs
import all SimpleTriplets.Outgroup
import all SimpleTriplets.Paths
import all SimpleTriplets.ReductionDefs
import all SimpleTriplets.Simplicity
import all SimpleTriplets.Solution
import all SimpleTriplets.Stack
import all SimpleTriplets.Substitute
import all SimpleTriplets.Transfer
import all SimpleTriplets.Verified
import all SimpleTriplets.Wedge
import all SimpleTriplets.Wrap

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
  [("lem:clades", ``SimpleTriplets.common_clade_test),
   ("lem:clades", ``SimpleTriplets.prime_sn_trivial),
   ("thm:simple", ``SimpleTriplets.data_well_formed),
   ("thm:simple", ``SimpleTriplets.simple_from_sn),
   ("thm:simple", ``SimpleTriplets.every_witness_simple),
   ("lem:stack", ``SimpleTriplets.stacked),
   ("lem:out", ``SimpleTriplets.separated_outgroups),
   ("lem:mark", ``SimpleTriplets.wrap_prime),
   ("lem:mark", ``SimpleTriplets.wrap_cost),
   ("lem:mark", ``SimpleTriplets.exact_wrap),
   ("thm:reduce", ``SimpleTriplets.prime_opt),
   ("thm:reduce", ``SimpleTriplets.bounded_overhead),
   ("thm:reduce", ``SimpleTriplets.exact_reduction),
   ("cor:threshold", ``SimpleTriplets.threshold_of_double_bounds),
   ("cor:threshold", ``SimpleTriplets.simultaneous_thresholds),
   ("lem:local", ``SimpleTriplets.local_unique),
   ("thm:distance", ``SimpleTriplets.internal_cost),
   ("thm:distance", ``SimpleTriplets.prime_distance),
   ("thm:connected", ``SimpleTriplets.prime_connected),
   ("thm:connected", ``SimpleTriplets.common_flip)]

elab "#verify_simpletriplets" : command => do
  let env ← getEnv
  let included : List Name := [`SimpleTriplets, `SimpleTriplets.Bridge, `SimpleTriplets.Cardinality, `SimpleTriplets.CellDefs, `SimpleTriplets.Core, `SimpleTriplets.CutDefs, `SimpleTriplets.Cuts, `SimpleTriplets.Defs, `SimpleTriplets.Degrees, `SimpleTriplets.Distance, `SimpleTriplets.LinkDefs, `SimpleTriplets.Links, `SimpleTriplets.Local, `SimpleTriplets.LocalDefs, `SimpleTriplets.Outgroup, `SimpleTriplets.Paths, `SimpleTriplets.ReductionDefs, `SimpleTriplets.Simplicity, `SimpleTriplets.Solution, `SimpleTriplets.Stack, `SimpleTriplets.Substitute, `SimpleTriplets.Transfer, `SimpleTriplets.Verified, `SimpleTriplets.Wedge, `SimpleTriplets.Wrap]
  let required : List Name := [`SimpleTripletsChallenge.common_clade_test, `SimpleTripletsChallenge.prime_sn_trivial, `SimpleTripletsChallenge.data_well_formed, `SimpleTripletsChallenge.simple_from_sn, `SimpleTripletsChallenge.every_witness_simple, `SimpleTripletsChallenge.stacked, `SimpleTripletsChallenge.separated_outgroups, `SimpleTripletsChallenge.wrap_prime, `SimpleTripletsChallenge.wrap_cost, `SimpleTripletsChallenge.exact_wrap, `SimpleTripletsChallenge.prime_opt, `SimpleTripletsChallenge.bounded_overhead, `SimpleTripletsChallenge.exact_reduction, `SimpleTripletsChallenge.threshold_of_double_bounds, `SimpleTripletsChallenge.simultaneous_thresholds, `SimpleTripletsChallenge.local_unique, `SimpleTripletsChallenge.internal_cost, `SimpleTripletsChallenge.prime_distance, `SimpleTripletsChallenge.prime_connected, `SimpleTripletsChallenge.common_flip]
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

#verify_simpletriplets
