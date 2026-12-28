module
public meta import Lean.Elab.Command
import all CharacterAnchors
import all CharacterAnchors.Anchors
import all CharacterAnchors.Attachment
import all CharacterAnchors.Bound
import all CharacterAnchors.Crossings
import all CharacterAnchors.Defs
import all CharacterAnchors.ExtendGraph
import all CharacterAnchors.ExtendSites
import all CharacterAnchors.FiniteCheck
import all CharacterAnchors.Fork
import all CharacterAnchors.Insert
import all CharacterAnchors.Internal
import all CharacterAnchors.Isolated
import all CharacterAnchors.Main
import all CharacterAnchors.Orient
import all CharacterAnchors.Origins
import all CharacterAnchors.Paths
import all CharacterAnchors.Pools
import all CharacterAnchors.Search
import all CharacterAnchors.SearchDefs
import all CharacterAnchors.Solution
import all CharacterAnchors.Witnesses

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
  [("lem:private", ``CharacterAnchors.privateAtLeaf),
   ("lem:pair", ``CharacterAnchors.pairsAnchor),
   ("lem:pair", ``CharacterAnchors.sampledAnchor),
   ("thm:pool", ``CharacterAnchors.soleCarrierForces),
   ("thm:pool", ``CharacterAnchors.twoSoleCarriers),
   ("thm:attach", ``CharacterAnchors.singleAttachment),
   ("thm:attach", ``CharacterAnchors.pairAttachment),
   ("prop:limits", ``CharacterAnchors.hiddenParentAmbiguity),
   ("lem:carrier", ``CharacterAnchors.observedOrigin),
   ("lem:carrier", ``CharacterAnchors.originDifference),
   ("lem:carrier", ``CharacterAnchors.observedGenome),
   ("lem:private", ``CharacterAnchors.privateSet),
   ("lem:pair", ``CharacterAnchors.differentAnchors),
   ("thm:pool", ``CharacterAnchors.normalLeafData),
   ("thm:pool", ``CharacterAnchors.hybridCoverage),
   ("thm:pool", ``CharacterAnchors.completeCandidates),
   ("lem:cross", ``CharacterAnchors.crossingCharacterization),
   ("thm:isolated", ``CharacterAnchors.isolatedRecognition),
   ("lem:orient", ``CharacterAnchors.separationActive),
   ("lem:orient", ``CharacterAnchors.orientPair),
   ("thm:recognize", ``CharacterAnchors.recognizeFork),
   ("thm:recognize", ``CharacterAnchors.fullTransmissionIff),
   ("prop:limits", ``CharacterAnchors.hybridParentExample),
   ("prop:limits", ``CharacterAnchors.activityAmbiguity),
   ("prop:limits", ``CharacterAnchors.internalExample),
   ("thm:attach", ``CharacterAnchors.attachmentCriterion),
   ("lem:bound", ``CharacterAnchors.vertexBounds),
   ("lem:bound", ``CharacterAnchors.attainedBounds),
   ("thm:search", ``CharacterAnchors.uniqueDecoration),
   ("thm:search", ``CharacterAnchors.exactSearch),
   ("thm:search", ``CharacterAnchors.exactRecognition)]

elab "#verify_anchors" : command => do
  let env ← getEnv
  let included : List Name := [`CharacterAnchors, `CharacterAnchors.Anchors, `CharacterAnchors.Attachment, `CharacterAnchors.Bound, `CharacterAnchors.Crossings, `CharacterAnchors.Defs, `CharacterAnchors.ExtendGraph, `CharacterAnchors.ExtendSites, `CharacterAnchors.FiniteCheck, `CharacterAnchors.Fork, `CharacterAnchors.Insert, `CharacterAnchors.Internal, `CharacterAnchors.Isolated, `CharacterAnchors.Main, `CharacterAnchors.Orient, `CharacterAnchors.Origins, `CharacterAnchors.Paths, `CharacterAnchors.Pools, `CharacterAnchors.Search, `CharacterAnchors.SearchDefs, `CharacterAnchors.Solution, `CharacterAnchors.Witnesses]
  let required : List Name := [`CharacterAnchorsChallenge.privateAtLeaf, `CharacterAnchorsChallenge.pairsAnchor, `CharacterAnchorsChallenge.sampledAnchor, `CharacterAnchorsChallenge.soleCarrierForces, `CharacterAnchorsChallenge.twoSoleCarriers, `CharacterAnchorsChallenge.singleAttachment, `CharacterAnchorsChallenge.pairAttachment, `CharacterAnchorsChallenge.hiddenParentAmbiguity, `CharacterAnchorsChallenge.observedOrigin, `CharacterAnchorsChallenge.originDifference, `CharacterAnchorsChallenge.observedGenome, `CharacterAnchorsChallenge.privateSet, `CharacterAnchorsChallenge.differentAnchors, `CharacterAnchorsChallenge.normalLeafData, `CharacterAnchorsChallenge.hybridCoverage, `CharacterAnchorsChallenge.completeCandidates, `CharacterAnchorsChallenge.crossingCharacterization, `CharacterAnchorsChallenge.isolatedRecognition, `CharacterAnchorsChallenge.separationActive, `CharacterAnchorsChallenge.orientPair, `CharacterAnchorsChallenge.recognizeFork, `CharacterAnchorsChallenge.fullTransmissionIff, `CharacterAnchorsChallenge.hybridParentExample, `CharacterAnchorsChallenge.activityAmbiguity, `CharacterAnchorsChallenge.internalExample, `CharacterAnchorsChallenge.attachmentCriterion, `CharacterAnchorsChallenge.vertexBounds, `CharacterAnchorsChallenge.attainedBounds, `CharacterAnchorsChallenge.uniqueDecoration, `CharacterAnchorsChallenge.exactSearch, `CharacterAnchorsChallenge.exactRecognition]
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

#verify_anchors
