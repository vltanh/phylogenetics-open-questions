module
public meta import Lean.Elab.Command
import all Decoding.Bare
import all Decoding.BlockLaw
import all Decoding.Blocks
import all Decoding.Certificate
import all Decoding.Columns
import all Decoding.Correlation
import all Decoding.Diagnostic
import all Decoding.DiagnosticsDef
import all Decoding.Empirical
import all Decoding.Exact
import all Decoding.Given
import all Decoding.Histories
import all Decoding.Incidence
import all Decoding.Main
import all Decoding.Majority
import all Decoding.Matched
import all Decoding.Modal
import all Decoding.Model
import all Decoding.Modes
import all Decoding.Tie
import all Decoding.Variation
import all Decoding.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`Decoding.Bare, `Decoding.BlockLaw, `Decoding.Blocks, `Decoding.Certificate, `Decoding.Columns, `Decoding.Correlation, `Decoding.Diagnostic, `Decoding.DiagnosticsDef, `Decoding.Empirical, `Decoding.Exact, `Decoding.Given, `Decoding.Histories, `Decoding.Incidence, `Decoding.Main, `Decoding.Majority, `Decoding.Matched, `Decoding.Modal, `Decoding.Model, `Decoding.Modes, `Decoding.Tie, `Decoding.Variation, `Decoding.Solution]
  let required : List Name := [`DecodingChallenge.majorityDecoder, `DecodingChallenge.modalCertificate, `DecodingChallenge.pairIncidences, `DecodingChallenge.missingSharp, `DecodingChallenge.bareSharp, `DecodingChallenge.matchedPath, `DecodingChallenge.stationaryScalarESS, `DecodingChallenge.conditionalSuccess, `DecodingChallenge.alignmentTVStrong, `DecodingChallenge.alignmentTV, `DecodingChallenge.scoreCertificate, `DecodingChallenge.sharpTrace, `DecodingChallenge.traceCertificate, `DecodingChallenge.decoderGeometric, `DecodingChallenge.decoderSuccess, `DecodingChallenge.pulseLag, `DecodingChallenge.pulseThreshold, `DecodingChallenge.pulseZero, `DecodingChallenge.pulseBounds, `DecodingChallenge.pulseESS, `DecodingChallenge.exactDecoderIff, `DecodingChallenge.exactSuccess, `DecodingChallenge.blockWinTail, `DecodingChallenge.blockTailBase, `DecodingChallenge.blockTailStep, `DecodingChallenge.worstHistory, `DecodingChallenge.historyTilt, `DecodingChallenge.traceMixture, `DecodingChallenge.markovExact, `DecodingChallenge.markovUniform, `DecodingChallenge.detailedBalance, `DecodingChallenge.pulseModesIndex, `DecodingChallenge.pulseProbability, `DecodingChallenge.pulseSuccess, `DecodingChallenge.finitePulseSuccess]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  for name in required do
    unless env.contains name do
      throwError "Solution declaration missing"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for name in required do
    unless checked.contains name do
      throwError "Solution declaration bypassed the library axiom check"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_pr
