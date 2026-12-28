module
public meta import Lean.Elab.Command
import all BlobLikelihood
import all BlobLikelihood.Defs
import all BlobLikelihood.Greedy
import all BlobLikelihood.Main
import all BlobLikelihood.OrderDefs
import all BlobLikelihood.Solution
import all BlobLikelihood.TableDefs
import all BlobLikelihood.Tables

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
  [("thm:criterion", ``BlobLikelihood.envelope_bound),
   ("thm:criterion", ``BlobLikelihood.envelope_exact_iff),
   ("cor:universal", ``BlobLikelihood.universal_collapse_iff),
   ("lem:dominance", ``BlobLikelihood.dominance_safe),
   ("lem:values", ``BlobLikelihood.jc_gall_values),
   ("prop:local", ``BlobLikelihood.jc_gall_gap),
   ("lem:stem", ``BlobLikelihood.mean_stem),
   ("lem:stem", ``BlobLikelihood.jc_stem_factor),
   ("thm:amplification", ``BlobLikelihood.scaffold_amplification),
   ("thm:amplification", ``BlobLikelihood.scaffold_ratio),
   ("cor:size", ``BlobLikelihood.arbitrary_size),
   ("thm:table", ``BlobLikelihood.frontier_exact),
   ("thm:table", ``BlobLikelihood.frontier_nonempty),
   ("thm:table", ``BlobLikelihood.frontier_best),
   ("lem:order", ``BlobLikelihood.stem_formula),
   ("lem:order", ``BlobLikelihood.stem_dual),
   ("lem:order", ``BlobLikelihood.ordered_stem),
   ("lem:order", ``BlobLikelihood.sharp_stem),
   ("lem:order", ``BlobLikelihood.sharp_product),
   ("lem:order", ``BlobLikelihood.eval_sharp),
   ("lem:order", ``BlobLikelihood.local_preference),
   ("thm:transfer", ``BlobLikelihood.transfer_context),
   ("thm:transfer", ``BlobLikelihood.transfer_optimal),
   ("thm:prefix", ``BlobLikelihood.prefix_iff),
   ("thm:prefix", ``BlobLikelihood.test_representative),
   ("thm:prefix", ``BlobLikelihood.representative_best),
   ("thm:combine", ``BlobLikelihood.combine_representatives),
   ("thm:combine", ``BlobLikelihood.jc_preserves_order)]

elab "#verify_bloblikelihood" : command => do
  let env ← getEnv
  let included : List Name := [`BlobLikelihood, `BlobLikelihood.Defs, `BlobLikelihood.Greedy, `BlobLikelihood.Main, `BlobLikelihood.OrderDefs, `BlobLikelihood.Solution, `BlobLikelihood.TableDefs, `BlobLikelihood.Tables]
  let required : List Name := [`BlobLikelihoodChallenge.envelope_bound, `BlobLikelihoodChallenge.envelope_exact_iff, `BlobLikelihoodChallenge.universal_collapse_iff, `BlobLikelihoodChallenge.dominance_safe, `BlobLikelihoodChallenge.jc_gall_values, `BlobLikelihoodChallenge.jc_gall_gap, `BlobLikelihoodChallenge.mean_stem, `BlobLikelihoodChallenge.jc_stem_factor, `BlobLikelihoodChallenge.scaffold_amplification, `BlobLikelihoodChallenge.scaffold_ratio, `BlobLikelihoodChallenge.arbitrary_size, `BlobLikelihoodChallenge.frontier_exact, `BlobLikelihoodChallenge.frontier_nonempty, `BlobLikelihoodChallenge.frontier_best, `BlobLikelihoodChallenge.stem_formula, `BlobLikelihoodChallenge.stem_dual, `BlobLikelihoodChallenge.ordered_stem, `BlobLikelihoodChallenge.sharp_stem, `BlobLikelihoodChallenge.sharp_product, `BlobLikelihoodChallenge.eval_sharp, `BlobLikelihoodChallenge.local_preference, `BlobLikelihoodChallenge.transfer_context, `BlobLikelihoodChallenge.transfer_optimal, `BlobLikelihoodChallenge.prefix_iff, `BlobLikelihoodChallenge.test_representative, `BlobLikelihoodChallenge.representative_best, `BlobLikelihoodChallenge.combine_representatives, `BlobLikelihoodChallenge.jc_preserves_order]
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

#verify_bloblikelihood
