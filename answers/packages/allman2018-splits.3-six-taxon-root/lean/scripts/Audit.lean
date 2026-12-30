module
public meta import Lean.Elab.Command
import all SixTaxonRoot
import all SixTaxonRoot.BoundedSample
import all SixTaxonRoot.Defs
import all SixTaxonRoot.Formulas
import all SixTaxonRoot.Law
import all SixTaxonRoot.Main
import all SixTaxonRoot.Means
import all SixTaxonRoot.PoolDefs
import all SixTaxonRoot.Quartet
import all SixTaxonRoot.QuartetDefs
import all SixTaxonRoot.Range
import all SixTaxonRoot.Sampling
import all SixTaxonRoot.SiteDefs
import all SixTaxonRoot.Solution
import all SixTaxonRoot.Symmetry
import all SixTaxonRoot.Tables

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
  [("prop:gaps", ``SixTaxonRoot.score_gap_left),
   ("prop:gaps", ``SixTaxonRoot.score_gap_right),
   ("thm:margin", ``SixTaxonRoot.root_score_margin),
   ("thm:margin", ``SixTaxonRoot.central_root_tie),
   ("thm:margin", ``SixTaxonRoot.margin_sharp_at_boundary),
   ("thm:margin", ``SixTaxonRoot.rooted_data_margin),
   ("thm:root", ``SixTaxonRoot.root_score_unique),
   ("thm:root", ``SixTaxonRoot.rooted_data_unique),
   ("thm:root", ``SixTaxonRoot.root_identifiable),
   ("thm:robust", ``SixTaxonRoot.dataScore_lipschitz),
   ("thm:robust", ``SixTaxonRoot.root_score_robust),
   ("thm:robust", ``SixTaxonRoot.empirical_winner_certified),
   ("lem:pool", ``SixTaxonRoot.pooled_probabilities),
   ("lem:pool", ``SixTaxonRoot.pooled_range),
   ("lem:pool", ``SixTaxonRoot.pooled_extreme),
   ("lem:pool", ``SixTaxonRoot.pooled_mean),
   ("thm:sample", ``SixTaxonRoot.contrast_tail),
   ("thm:sample", ``SixTaxonRoot.pooled_root_error),
   ("thm:small", ``SixTaxonRoot.quartet_ambiguity)]

elab "#verify_sixtaxonroot" : command => do
  let env ← getEnv
  let included : List Name := [`SixTaxonRoot, `SixTaxonRoot.BoundedSample, `SixTaxonRoot.Defs, `SixTaxonRoot.Formulas, `SixTaxonRoot.Law, `SixTaxonRoot.Main, `SixTaxonRoot.Means, `SixTaxonRoot.PoolDefs, `SixTaxonRoot.Quartet, `SixTaxonRoot.QuartetDefs, `SixTaxonRoot.Range, `SixTaxonRoot.Sampling, `SixTaxonRoot.SiteDefs, `SixTaxonRoot.Solution, `SixTaxonRoot.Symmetry, `SixTaxonRoot.Tables]
  let required : List Name := [`SixTaxonRootChallenge.score_gap_left, `SixTaxonRootChallenge.score_gap_right, `SixTaxonRootChallenge.root_score_margin, `SixTaxonRootChallenge.central_root_tie, `SixTaxonRootChallenge.margin_sharp_at_boundary, `SixTaxonRootChallenge.rooted_data_margin, `SixTaxonRootChallenge.root_score_unique, `SixTaxonRootChallenge.rooted_data_unique, `SixTaxonRootChallenge.root_identifiable, `SixTaxonRootChallenge.dataScore_lipschitz, `SixTaxonRootChallenge.root_score_robust, `SixTaxonRootChallenge.empirical_winner_certified, `SixTaxonRootChallenge.pooled_probabilities, `SixTaxonRootChallenge.pooled_range, `SixTaxonRootChallenge.pooled_extreme, `SixTaxonRootChallenge.pooled_mean, `SixTaxonRootChallenge.contrast_tail, `SixTaxonRootChallenge.pooled_root_error, `SixTaxonRootChallenge.quartet_ambiguity]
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

#verify_sixtaxonroot
