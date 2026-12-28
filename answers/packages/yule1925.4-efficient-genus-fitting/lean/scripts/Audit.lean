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

/- Enforce the axiom policy for every declaration of every package module and Solution. -/
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (m,d) in env.header.moduleNames.zip env.header.moduleData do
    if (`YuleFit).isPrefixOf m then
      for c in d.constNames do
        let axioms ← Lean.collectAxioms c
        for ax in axioms do
          unless ax ∈ allowed do throwError "{c} depends on {ax}"
        checked := checked+1
  unless checked > 0 do throwError "No package declarations found"
  logInfo m!"Audited {checked} declarations in YuleFit and its Solution; only standard axioms."
