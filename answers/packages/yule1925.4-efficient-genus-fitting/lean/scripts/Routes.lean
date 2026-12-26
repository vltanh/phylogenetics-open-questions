module
public meta import Lean.Elab.Command
import all YuleFit.ActualExpansion
import all YuleFit.ActualSamplingLimits
import all YuleFit.AtomDerivatives
import all YuleFit.BetaDecay
import all YuleFit.BetaMoments
import all YuleFit.CharacteristicTransfer
import all YuleFit.CovarianceOrder
import all YuleFit.CutoffDerivatives
import all YuleFit.Defs
import all YuleFit.DerivativeEnvelopes
import all YuleFit.Derivatives
import all YuleFit.DifferentiatedSums
import all YuleFit.EmpiricalAlgebra
import all YuleFit.Envelopes
import all YuleFit.ExponentialLimit
import all YuleFit.ExponentialUpdate
import all YuleFit.GeometricIntegrals
import all YuleFit.HessianExpectation
import all YuleFit.InfluenceMoments
import all YuleFit.InformationContinuous
import all YuleFit.LinearCLT
import all YuleFit.LinearUpdate
import all YuleFit.LogBounds
import all YuleFit.LogTensors
import all YuleFit.Main
import all YuleFit.MeanSmooth
import all YuleFit.MomentCurve
import all YuleFit.MomentCurveLimits
import all YuleFit.MomentCurveMonotone
import all YuleFit.MomentIntegrals
import all YuleFit.MomentInverse
import all YuleFit.MomentRange
import all YuleFit.MomentSmooth
import all YuleFit.Moments
import all YuleFit.PairDifferential
import all YuleFit.PairMatrix
import all YuleFit.ParameterIntegral
import all YuleFit.PolynomialBounds
import all YuleFit.PolynomialMoments
import all YuleFit.ProbabilityDifferential
import all YuleFit.ProbabilitySmooth
import all YuleFit.ProbabilityTensors
import all YuleFit.ProjectionGram
import all YuleFit.RateBounds
import all YuleFit.RateLocalBounds
import all YuleFit.RateTensors
import all YuleFit.ResponseJacobian
import all YuleFit.SampleCharacteristic
import all YuleFit.SampleConvergence
import all YuleFit.SampleHessianLimits
import all YuleFit.SampleMoments
import all YuleFit.SampleOperations
import all YuleFit.SampleProducts
import all YuleFit.SamplingLaw
import all YuleFit.ScoreCross
import all YuleFit.ScoreEnvelopes
import all YuleFit.ScoreGram
import all YuleFit.ScoreInner
import all YuleFit.ScoreLawMoments
import all YuleFit.ScoreModelGeometry
import all YuleFit.ScoreSmooth
import all YuleFit.ScoreTaylor
import all YuleFit.SecondProbabilitySums
import all YuleFit.ShapeDerivatives
import all YuleFit.ShapeLogIntegrals
import all YuleFit.StartInverse
import all YuleFit.StartSampling
import all YuleFit.StrictInverseOrder
import all YuleFit.SummaryGram
import all YuleFit.SummarySampling
import all YuleFit.TailDirectionIntegral
import all YuleFit.TailIntegralDerivatives
import all YuleFit.TailIntegrals
import all YuleFit.TailKernel
import all YuleFit.TailNormalization
import all YuleFit.TailScore
import all YuleFit.TailScoreLimits
import all YuleFit.TaylorBounds
import all YuleFit.TaylorIdentifiability
import all YuleFit.TensorEnvelopes
import all YuleFit.UniformEnvelopes
import all YuleFit.Solution

open Lean Elab Command

namespace Routes
meta def results : List (String × Name) :=
  [("start", ``YuleFit.prob_positive),
   ("start", ``YuleFit.jac_algebra),
   ("start", ``YuleFit.jac_positive),
   ("gain", ``YuleFit.rank_from_tail),
   ("gain", ``YuleFit.affine_forces_coefficients),
   ("gain", ``YuleFit.score_not_affine),
   ("gain", ``YuleFit.information_strict),
   ("efficient", ``YuleFit.one_step_both_coordinates),
   ("start", ``YuleFit.mass_and_moments),
   ("gain", ``YuleFit.score_gradient),
   ("start", ``YuleFit.moment_range),
   ("gain", ``YuleFit.residual_summable),
   ("gain", ``YuleFit.information_strict_model),
   ("gain", ``YuleFit.strict_information_order),
   ("gain", ``YuleFit.strict_covariance),
   ("efficient", ``YuleFit.estimate_positive),
   ("efficient", ``YuleFit.linear_expansion),
   ("efficient", ``YuleFit.efficient_one_step),
   ("start", ``YuleFit.mass_and_moments_core),
   ("start", ``YuleFit.moment_range_core),
   ("start", ``YuleFit.mean_jac_positive_core),
   ("gain", ``YuleFit.affine_forces_coefficients_core),
   ("gain", ``YuleFit.information_posDef_core),
   ("efficient", ``YuleFit.actual_estimate_scaled_vanishes),
   ("efficient", ``YuleFit.linear_score_characteristic_limit)]

meta def used (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some ci => ci.type.getUsedConstants
  | none => #[]

run_cmd do
  let env ← getEnv
  let mut library : NameSet := {}
  for (m,d) in env.header.moduleNames.zip env.header.moduleData do
    if (`YuleFit).isPrefixOf m then
      for n in d.constNames do library := library.insert n
  let roots := results.map (·.2)
  let mut rows : Array String := #[]
  for (label,n) in results do
    let mut visited : NameSet := {}
    let mut stack := (used env n).toList
    let mut found : Array Name := #[]
    while true do
      match stack with
      | [] => break
      | x :: rest =>
        stack := rest
        if x == n || visited.contains x then continue
        visited := visited.insert x
        if roots.contains x then
          found := found.push x
          continue
        if library.contains x then
          stack := (used env x).toList ++ stack
    rows := rows.push (s!"{label}\t{n}\t{label}" ++
      if found.isEmpty then "" else "\t" ++ String.intercalate "," (found.toList.map toString))
  IO.FS.createDirAll "../checks/runtime"
  IO.FS.writeFile "../checks/runtime/route-deps.tsv" (String.intercalate "\n" rows.toList ++ "\n")
  logInfo m!"Recorded numbered-result routes for {results.length} explicit statement/core correspondences."
end Routes
