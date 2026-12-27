module
public meta import Lean.Elab.Command
import all LinkedPattern
import all LinkedPattern.Bound
import all LinkedPattern.Clone
import all LinkedPattern.Defs
import all LinkedPattern.Display
import all LinkedPattern.Fitch
import all LinkedPattern.Greedy
import all LinkedPattern.Main
import all LinkedPattern.Method
import all LinkedPattern.Optimum
import all LinkedPattern.Order
import all LinkedPattern.Restrict
import all LinkedPattern.Rooting
import all LinkedPattern.Runs
import all LinkedPattern.Scores
import all LinkedPattern.Short
import all LinkedPattern.Solution
import all LinkedPattern.Strips
import all LinkedPattern.Table
import all LinkedPattern.Tags
import all LinkedPattern.Transfer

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
  [("lem:runs", ``LinkedPattern.discardConstants),
   ("lem:runs", ``LinkedPattern.constantRunParents),
   ("lem:path", ``LinkedPattern.tagDistanceTest),
   ("lem:rows", ``LinkedPattern.fourCopies),
   ("lem:fitch", ``LinkedPattern.fitchEdge),
   ("lem:dummy", ``LinkedPattern.dummyReduction),
   ("lem:splice", ``LinkedPattern.profileReplacement),
   ("lem:dummy", ``LinkedPattern.completeTaggedSearch),
   ("lem:seed", ``LinkedPattern.treeSeed),
   ("lem:delete", ``LinkedPattern.deleteTaxa),
   ("lem:rows", ``LinkedPattern.rowKernel),
   ("lem:runs", ``LinkedPattern.patternCost),
   ("lem:bit", ``LinkedPattern.mismatchBit),
   ("thm:scan", ``LinkedPattern.blockMinimum),
   ("thm:scan", ``LinkedPattern.acceleratedScore),
   ("lem:splice", ``LinkedPattern.spliceProfiles),
   ("lem:splice", ``LinkedPattern.bestProfile),
   ("thm:exact", ``LinkedPattern.sharedSearch),
   ("thm:exact", ``LinkedPattern.exactKernelSearch),
   ("lem:prim", ``LinkedPattern.greedyTree),
   ("thm:approx", ``LinkedPattern.tourLowerBound),
   ("thm:approx", ``LinkedPattern.approximation),
   ("thm:approx", ``LinkedPattern.refinement),
   ("lem:bit", ``LinkedPattern.nestedProfiles),
   ("lem:delete", ``LinkedPattern.restrictParents),
   ("thm:reduced", ``LinkedPattern.reducedApproximation),
   ("lem:fitch", ``LinkedPattern.message),
   ("lem:fitch", ``LinkedPattern.root_minimum),
   ("lem:fitch", ``LinkedPattern.root_swap),
   ("lem:fitch", ``LinkedPattern.root_shift),
   ("lem:dummy", ``LinkedPattern.display_site),
   ("lem:dummy", ``LinkedPattern.valid_site),
   ("lem:dummy", ``LinkedPattern.equal_scores),
   ("lem:path", ``LinkedPattern.tag_facts),
   ("lem:path", ``LinkedPattern.enough),
   ("lem:seed", ``LinkedPattern.tree_network),
   ("lem:delete", ``LinkedPattern.project),
   ("lem:rows", ``LinkedPattern.kernel_min),
   ("lem:rows", ``LinkedPattern.cover_size),
   ("lem:rows", ``LinkedPattern.extend),
   ("lem:bit", ``LinkedPattern.bit_cost),
   ("lem:bit", ``LinkedPattern.masks_at_edge),
   ("thm:scan", ``LinkedPattern.scan_min),
   ("thm:scan", ``LinkedPattern.block_score),
   ("thm:scan", ``LinkedPattern.product_correct),
   ("thm:scan", ``LinkedPattern.table_correct),
   ("lem:splice", ``LinkedPattern.Preferred.join),
   ("lem:splice", ``LinkedPattern.selected_rep),
   ("lem:splice", ``LinkedPattern.paid_le),
   ("thm:exact", ``LinkedPattern.profile_candidate),
   ("thm:exact", ``LinkedPattern.table_min),
   ("lem:prim", ``LinkedPattern.prim_cut),
   ("lem:prim", ``LinkedPattern.seed_at),
   ("lem:prim", ``LinkedPattern.prim_exists),
   ("lem:tour", ``LinkedPattern.common_order),
   ("lem:tour", ``LinkedPattern.circ_le),
   ("thm:approx", ``LinkedPattern.mst_bound),
   ("thm:approx", ``LinkedPattern.greedy_approx),
   ("thm:approx", ``LinkedPattern.greedy_certificate)]

elab "#audit_covered" : command => do
  let env ← getEnv
  let included : List Name := [`LinkedPattern, `LinkedPattern.Bound, `LinkedPattern.Clone, `LinkedPattern.Defs, `LinkedPattern.Display, `LinkedPattern.Fitch, `LinkedPattern.Greedy, `LinkedPattern.Main, `LinkedPattern.Method, `LinkedPattern.Optimum, `LinkedPattern.Order, `LinkedPattern.Restrict, `LinkedPattern.Rooting, `LinkedPattern.Runs, `LinkedPattern.Scores, `LinkedPattern.Short, `LinkedPattern.Solution, `LinkedPattern.Strips, `LinkedPattern.Table, `LinkedPattern.Tags, `LinkedPattern.Transfer]
  let required : List Name := [`LinkedPatternChallenge.discardConstants, `LinkedPatternChallenge.constantRunParents, `LinkedPatternChallenge.tagDistanceTest, `LinkedPatternChallenge.fourCopies, `LinkedPatternChallenge.fitchEdge, `LinkedPatternChallenge.dummyReduction, `LinkedPatternChallenge.profileReplacement, `LinkedPatternChallenge.completeTaggedSearch, `LinkedPatternChallenge.treeSeed, `LinkedPatternChallenge.deleteTaxa, `LinkedPatternChallenge.rowKernel, `LinkedPatternChallenge.patternCost, `LinkedPatternChallenge.mismatchBit, `LinkedPatternChallenge.blockMinimum, `LinkedPatternChallenge.acceleratedScore, `LinkedPatternChallenge.spliceProfiles, `LinkedPatternChallenge.bestProfile, `LinkedPatternChallenge.sharedSearch, `LinkedPatternChallenge.exactKernelSearch, `LinkedPatternChallenge.greedyTree, `LinkedPatternChallenge.tourLowerBound, `LinkedPatternChallenge.approximation, `LinkedPatternChallenge.refinement, `LinkedPatternChallenge.nestedProfiles, `LinkedPatternChallenge.restrictParents, `LinkedPatternChallenge.reducedApproximation]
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
