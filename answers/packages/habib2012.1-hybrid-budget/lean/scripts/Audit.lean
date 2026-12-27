module
public meta import Lean.Elab.Command
import all HybridBudget
import all HybridBudget.Board
import all HybridBudget.BoardProof
import all HybridBudget.Comb
import all HybridBudget.Comb3
import all HybridBudget.Comb4
import all HybridBudget.CombDefs
import all HybridBudget.Bypass
import all HybridBudget.Connect
import all HybridBudget.ConnectLevel
import all HybridBudget.Cut
import all HybridBudget.Defs
import all HybridBudget.Diamond
import all HybridBudget.Equivalence
import all HybridBudget.Export
import all HybridBudget.Frame
import all HybridBudget.Freeze
import all HybridBudget.Graft
import all HybridBudget.Hierarchy
import all HybridBudget.Index
import all HybridBudget.Lower
import all HybridBudget.Main
import all HybridBudget.Modules
import all HybridBudget.NetworkGraph
import all HybridBudget.Normalize
import all HybridBudget.Paint
import all HybridBudget.Paired
import all HybridBudget.Pairing
import all HybridBudget.Patch
import all HybridBudget.Search
import all HybridBudget.SearchDefs
import all HybridBudget.Sharp
import all HybridBudget.Slim
import all HybridBudget.Solution
import all HybridBudget.Solver
import all HybridBudget.Spine
import all HybridBudget.Stage
import all HybridBudget.Tables
import all HybridBudget.Transfer
import all HybridBudget.Universal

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
  [("lem:restrict", ``HybridBudget.restrictWitness),
   ("thm:prune", ``HybridBudget.pruneSN),
   ("thm:confluence", ``HybridBudget.coreExists),
   ("thm:confluence", ``HybridBudget.uniqueCore),
   ("lem:spines", ``HybridBudget.universalLinear),
   ("lem:spines", ``HybridBudget.universalBudget),
   ("thm:budget", ``HybridBudget.normalizedBudget),
   ("thm:budget", ``HybridBudget.linearBudget),
   ("thm:sharp", ``HybridBudget.universalExact),
   ("lem:codes", ``HybridBudget.vertexCount),
   ("lem:codes", ``HybridBudget.codeCount),
   ("thm:fpt", ``HybridBudget.exactSearch),
   ("thm:fpt", ``HybridBudget.coreSearch),
   ("lem:global", ``HybridBudget.moduleTotalLower),
   ("thm:lower", ``HybridBudget.moduleCapLower),
   ("prop:core", ``HybridBudget.modulesIrreducible),
   ("thm:family", ``HybridBudget.capTwoExact),
   ("thm:family", ``HybridBudget.capThreeOptimal),
   ("cor:cherry", ``HybridBudget.cherryBound),
   ("cor:cherry", ``HybridBudget.capThreeUpper),
   ("cor:cherry", ``HybridBudget.capThreeExact),
   ("thm:comb", ``HybridBudget.combOptimal),
   ("thm:pack", ``HybridBudget.packedUpper),
   ("thm:pack", ``HybridBudget.packedOptimal)]

elab "#audit_hybrids" : command => do
  let env ← getEnv
  let included : List Name := [`HybridBudget, `HybridBudget.Board, `HybridBudget.BoardProof, `HybridBudget.Comb, `HybridBudget.Comb3, `HybridBudget.Comb4, `HybridBudget.CombDefs, `HybridBudget.Bypass, `HybridBudget.Connect, `HybridBudget.ConnectLevel, `HybridBudget.Cut, `HybridBudget.Defs, `HybridBudget.Diamond, `HybridBudget.Equivalence, `HybridBudget.Export, `HybridBudget.Frame, `HybridBudget.Freeze, `HybridBudget.Graft, `HybridBudget.Hierarchy, `HybridBudget.Index, `HybridBudget.Lower, `HybridBudget.Main, `HybridBudget.Modules, `HybridBudget.NetworkGraph, `HybridBudget.Normalize, `HybridBudget.Paint, `HybridBudget.Paired, `HybridBudget.Pairing, `HybridBudget.Patch, `HybridBudget.Search, `HybridBudget.SearchDefs, `HybridBudget.Sharp, `HybridBudget.Slim, `HybridBudget.Solution, `HybridBudget.Solver, `HybridBudget.Spine, `HybridBudget.Stage, `HybridBudget.Tables, `HybridBudget.Transfer, `HybridBudget.Universal]
  let required : List Name := [`HybridBudgetChallenge.restrictWitness, `HybridBudgetChallenge.pruneSN, `HybridBudgetChallenge.coreExists, `HybridBudgetChallenge.uniqueCore, `HybridBudgetChallenge.universalLinear, `HybridBudgetChallenge.universalBudget, `HybridBudgetChallenge.normalizedBudget, `HybridBudgetChallenge.linearBudget, `HybridBudgetChallenge.universalExact, `HybridBudgetChallenge.vertexCount, `HybridBudgetChallenge.codeCount, `HybridBudgetChallenge.exactSearch, `HybridBudgetChallenge.coreSearch, `HybridBudgetChallenge.moduleTotalLower, `HybridBudgetChallenge.moduleCapLower, `HybridBudgetChallenge.modulesIrreducible, `HybridBudgetChallenge.capTwoExact, `HybridBudgetChallenge.capThreeOptimal, `HybridBudgetChallenge.cherryBound, `HybridBudgetChallenge.capThreeUpper, `HybridBudgetChallenge.capThreeExact, `HybridBudgetChallenge.combOptimal, `HybridBudgetChallenge.packedUpper, `HybridBudgetChallenge.packedOptimal]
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

#audit_hybrids
