module
public meta import Lean.Elab.Command
import all SequenceQuartets
import all SequenceQuartets.Alignment
import all SequenceQuartets.AlignmentDefs
import all SequenceQuartets.Anchor
import all SequenceQuartets.Calibration
import all SequenceQuartets.Consistency
import all SequenceQuartets.Decode
import all SequenceQuartets.Emission
import all SequenceQuartets.GraphDefs
import all SequenceQuartets.Marker
import all SequenceQuartets.MarkerDefs
import all SequenceQuartets.MarkerInference
import all SequenceQuartets.Matrices
import all SequenceQuartets.MatrixDefs
import all SequenceQuartets.Mixture
import all SequenceQuartets.Pipeline
import all SequenceQuartets.PipelineDefs
import all SequenceQuartets.Quartet
import all SequenceQuartets.Resolve
import all SequenceQuartets.SampleDefs
import all SequenceQuartets.Sampling
import all SequenceQuartets.Sequences
import all SequenceQuartets.SignalDefs
import all SequenceQuartets.Solution
import all SequenceQuartets.Statements
import all SequenceQuartets.Tolerance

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
  [("lem:anchor", ``SequenceQuartets.anchor_exists),
   ("thm:display", ``SequenceQuartets.quartet_display),
   ("lem:cut", ``SequenceQuartets.unique_cut),
   ("thm:resolve", ``SequenceQuartets.resolve_correct),
   ("thm:pipeline", ``SequenceQuartets.pipeline),
   ("lem:triple", ``SequenceQuartets.triple_bracket),
   ("lem:triple", ``SequenceQuartets.triple_exact),
   ("thm:decode", ``SequenceQuartets.decode),
   ("lem:bracket", ``SequenceQuartets.bracket_to_quartet),
   ("thm:decode", ``SequenceQuartets.contains),
   ("thm:uniform", ``SequenceQuartets.scale_positive),
   ("thm:uniform", ``SequenceQuartets.uniform_error),
   ("lem:calibration", ``SequenceQuartets.calibrate),
   ("thm:finite", ``SequenceQuartets.confidence),
   ("thm:finite", ``SequenceQuartets.recovery),
   ("thm:finite", ``SequenceQuartets.finite_alignment),
   ("lem:margin", ``SequenceQuartets.eventual_margin),
   ("lem:rate", ``SequenceQuartets.shrinking_risk),
   ("thm:consistent", ``SequenceQuartets.consistent),
   ("lem:trace", ``SequenceQuartets.trace_order),
   ("prop:matrix", ``SequenceQuartets.matrix_weak),
   ("prop:matrix", ``SequenceQuartets.matrix_separated),
   ("prop:mixture", ``SequenceQuartets.cycle_shape),
   ("prop:mixture", ``SequenceQuartets.cycle_exception),
   ("lem:raw", ``SequenceQuartets.tally_trace),
   ("lem:raw", ``SequenceQuartets.agreement),
   ("lem:raw", ``SequenceQuartets.block_sampling),
   ("thm:sequence", ``SequenceQuartets.sequence_region),
   ("thm:sequence", ``SequenceQuartets.sequence_consistency),
   ("lem:emission", ``SequenceQuartets.marker_normalized),
   ("lem:emission", ``SequenceQuartets.score_range),
   ("lem:emission", ``SequenceQuartets.emission_identity),
   ("prop:signal", ``SequenceQuartets.marker_mean),
   ("prop:signal", ``SequenceQuartets.marker_signal),
   ("lem:sample", ``SequenceQuartets.marker_sampling),
   ("thm:marker", ``SequenceQuartets.marker_decode),
   ("thm:marker", ``SequenceQuartets.marker_finite),
   ("thm:limit", ``SequenceQuartets.marker_eventual),
   ("thm:limit", ``SequenceQuartets.marker_consistency)]

elab "#audit_splits" : command => do
  let env ← getEnv
  let included : List Name := [`SequenceQuartets, `SequenceQuartets.Alignment, `SequenceQuartets.AlignmentDefs, `SequenceQuartets.Anchor, `SequenceQuartets.Calibration, `SequenceQuartets.Consistency, `SequenceQuartets.Decode, `SequenceQuartets.Emission, `SequenceQuartets.GraphDefs, `SequenceQuartets.Marker, `SequenceQuartets.MarkerDefs, `SequenceQuartets.MarkerInference, `SequenceQuartets.Matrices, `SequenceQuartets.MatrixDefs, `SequenceQuartets.Mixture, `SequenceQuartets.Pipeline, `SequenceQuartets.PipelineDefs, `SequenceQuartets.Quartet, `SequenceQuartets.Resolve, `SequenceQuartets.SampleDefs, `SequenceQuartets.Sampling, `SequenceQuartets.Sequences, `SequenceQuartets.SignalDefs, `SequenceQuartets.Solution, `SequenceQuartets.Statements, `SequenceQuartets.Tolerance]
  let required : List Name := [`SequenceQuartetsChallenge.anchor_exists, `SequenceQuartetsChallenge.quartet_display, `SequenceQuartetsChallenge.unique_cut, `SequenceQuartetsChallenge.resolve_correct, `SequenceQuartetsChallenge.pipeline, `SequenceQuartetsChallenge.triple_bracket, `SequenceQuartetsChallenge.triple_exact, `SequenceQuartetsChallenge.decode, `SequenceQuartetsChallenge.bracket_to_quartet, `SequenceQuartetsChallenge.contains, `SequenceQuartetsChallenge.scale_positive, `SequenceQuartetsChallenge.uniform_error, `SequenceQuartetsChallenge.calibrate, `SequenceQuartetsChallenge.confidence, `SequenceQuartetsChallenge.recovery, `SequenceQuartetsChallenge.finite_alignment, `SequenceQuartetsChallenge.eventual_margin, `SequenceQuartetsChallenge.shrinking_risk, `SequenceQuartetsChallenge.consistent, `SequenceQuartetsChallenge.trace_order, `SequenceQuartetsChallenge.matrix_weak, `SequenceQuartetsChallenge.matrix_separated, `SequenceQuartetsChallenge.cycle_shape, `SequenceQuartetsChallenge.cycle_exception, `SequenceQuartetsChallenge.tally_trace, `SequenceQuartetsChallenge.agreement, `SequenceQuartetsChallenge.block_sampling, `SequenceQuartetsChallenge.sequence_region, `SequenceQuartetsChallenge.sequence_consistency, `SequenceQuartetsChallenge.marker_normalized, `SequenceQuartetsChallenge.score_range, `SequenceQuartetsChallenge.emission_identity, `SequenceQuartetsChallenge.marker_mean, `SequenceQuartetsChallenge.marker_signal, `SequenceQuartetsChallenge.marker_sampling, `SequenceQuartetsChallenge.marker_decode, `SequenceQuartetsChallenge.marker_finite, `SequenceQuartetsChallenge.marker_eventual, `SequenceQuartetsChallenge.marker_consistency]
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

#audit_splits
