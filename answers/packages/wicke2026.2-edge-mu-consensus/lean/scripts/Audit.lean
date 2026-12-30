module
public meta import Lean.Elab.Command
import all EdgeMuConsensus
import all EdgeMuConsensus.Conditional
import all EdgeMuConsensus.Main
import all EdgeMuConsensus.Model
import all EdgeMuConsensus.Optimize
import all EdgeMuConsensus.PathDefs
import all EdgeMuConsensus.Paths
import all EdgeMuConsensus.SearchDefs
import all EdgeMuConsensus.Signature
import all EdgeMuConsensus.Solution
import all EdgeMuConsensus.Summary
import all EdgeMuConsensus.TableBound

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
  [("lem:entry", ``EdgeMuConsensusProof.invariant_entry_sum),
   ("lem:suffix", ``EdgeMuConsensusProof.suffix_vector_injective),
   ("lem:increment", ``EdgeMuConsensusProof.integer_multiplicity_increment),
   ("lem:loss", ``EdgeMuConsensusProof.additive_profile_loss),
   ("lem:chain", ``EdgeMuConsensusProof.chain_subset_recurrence),
   ("lem:split", ``EdgeMuConsensusProof.complementary_paths_optimal),
   ("lem:interaction", ``EdgeMuConsensusProof.variable_hybrid_loss_not_separable),
   ("lem:merge", ``EdgeMuConsensusProof.disjoint_merge),
   ("lem:double", ``EdgeMuConsensusProof.double_exit),
   ("lem:price", ``EdgeMuConsensusProof.tariff_local),
   ("lem:thin", ``EdgeMuConsensusProof.thin_exact),
   ("thm:replace", ``EdgeMuConsensusProof.plan_replacement),
   ("thm:joint", ``EdgeMuConsensusProof.joint_optimum),
   ("lem:size", ``EdgeMuConsensusProof.table_bound),
   ("lem:charge", ``EdgeMuConsensusProof.multiset_charges),
   ("lem:tag", ``EdgeMuConsensusProof.tagged_injective)]

elab "#verify_edgemuconsensus" : command => do
  let env ← getEnv
  let included : List Name := [`EdgeMuConsensus, `EdgeMuConsensus.Conditional, `EdgeMuConsensus.Main, `EdgeMuConsensus.Model, `EdgeMuConsensus.Optimize, `EdgeMuConsensus.PathDefs, `EdgeMuConsensus.Paths, `EdgeMuConsensus.SearchDefs, `EdgeMuConsensus.Signature, `EdgeMuConsensus.Solution, `EdgeMuConsensus.Summary, `EdgeMuConsensus.TableBound]
  let required : List Name := [`EdgeMuConsensusDraft.invariant_entry_sum, `EdgeMuConsensusDraft.suffix_vector_injective, `EdgeMuConsensusDraft.integer_multiplicity_increment, `EdgeMuConsensusDraft.additive_profile_loss, `EdgeMuConsensusDraft.chain_subset_recurrence, `EdgeMuConsensusDraft.complementary_paths_optimal, `EdgeMuConsensusDraft.variable_hybrid_loss_not_separable, `EdgeMuConsensusDraft.disjoint_merge, `EdgeMuConsensusDraft.double_exit, `EdgeMuConsensusDraft.tariff_local, `EdgeMuConsensusDraft.thin_exact, `EdgeMuConsensusDraft.plan_replacement, `EdgeMuConsensusDraft.joint_optimum, `EdgeMuConsensusDraft.table_bound, `EdgeMuConsensusDraft.multiset_charges, `EdgeMuConsensusDraft.tagged_injective]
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

#verify_edgemuconsensus
