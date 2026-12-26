module

public import LongIndelLength.Main

@[expose] public section

open MeasureTheory
open scoped BigOperators

open LongIndelLength

namespace LongIndelLengthChallenge

/-- Theorem 1, determinant factorization of the joint law at a true homology. -/
theorem true_pair_determinant {q : ℕ} (stationary : Fin q → ℝ)
    (ancestralToA ancestralToB : JointTable q) :
    (jointTable stationary ancestralToA ancestralToB).det =
      (∏ i, stationary i) * ancestralToA.det * ancestralToB.det :=
  LongIndelLength.true_pair_determinant stationary ancestralToA ancestralToB

/-- Theorem 1, valid for an estimated matching that depends on the letters. -/
theorem matching_error {Pair State : Type*} [DecidableEq Pair] [DecidableEq State]
    (truth estimated : Finset Pair) (hTruth : truth.Nonempty) (hEst : estimated.Nonempty)
    (letters : Pair → State) (symbol : State) :
    |frequency truth letters symbol - frequency estimated letters symbol| ≤
      alignmentTolerance truth estimated :=
  LongIndelLength.matching_error truth estimated hTruth hEst letters symbol

/-- Theorem 1, interpolate between two nonnegative, normalized joint matrices. -/
theorem determinant_lipschitz {q : ℕ} (left right : JointTable q)
    (hLeft : jointProbability left) (hRight : jointProbability right) :
    |left.det - right.det| ≤ entrywiseDist left right :=
  LongIndelLength.determinant_lipschitz left right hLeft hRight

/-- Theorem 1, determinant to log-distance error. -/
theorem logdet_perturbation {q : ℕ} (truth estimate : JointTable q)
    (hTruth : jointProbability truth) (hEstimate : jointProbability estimate)
    (rho w : ℝ) (hRho : 0 < rho) (hW : 0 < w)
    (hFloor : rho ≤ truth.det)
    (hEntries : ∀ i j, |truth i j - estimate i j| ≤ entryTolerance q rho w)
    (hq : 0 < q) :
    0 < estimate.det ∧ |logDet truth - logDet estimate| ≤ w / 4 :=
  LongIndelLength.logdet_perturbation truth estimate hTruth hEstimate rho w hRho hW hFloor hEntries hq

/-- Theorem 1, comparison by four-point margins. -/
theorem quartet_order (trueSmall trueRival estimateSmall estimateRival width : ℝ)
    (hWidth : 0 < width) (hGap : 2 * width ≤ trueRival - trueSmall)
    (hSmall : |trueSmall - estimateSmall| ≤ width / 2)
    (hRival : |trueRival - estimateRival| ≤ width / 2) :
    estimateSmall < estimateRival :=
  LongIndelLength.quartet_order trueSmall trueRival estimateSmall estimateRival width hWidth hGap hSmall hRival

/-- Theorem 2, convex one-jump estimate for the capped-block process. -/
theorem capped_jump (z jump cap : ℝ) (hZ : 0 < z ∧ z ≤ 1)
    (hCap : 0 < cap) (hJump : 0 ≤ jump ∧ jump ≤ cap) :
    z ^ (-jump / cap) - 1 ≤ (jump / cap) * (z⁻¹ - 1) :=
  LongIndelLength.capped_jump z jump cap hZ hCap hJump

/-- Theorem 2, the length-k event contribution before summing its starts. -/
theorem light_tail_jump (s jump length : ℝ) (hS : 0 ≤ s)
    (hLength : 0 < length) (hJump : 0 ≤ jump ∧ jump ≤ length) :
    Real.exp (s * jump) - 1 ≤ (jump / length) * (Real.exp (s * length) - 1) :=
  LongIndelLength.light_tail_jump s jump length hS hLength hJump

/-- Theorem 2, the capped Chernoff argument at the MGF interface. -/
theorem capped_lower_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (survivors : Ω → ℝ) (hMeas : Measurable survivors)
    (rootLength cap survival epsilon : ℝ)
    (hRoot : 0 < rootLength) (hCap : 0 < cap) (hSurvival : 0 < survival ∧ survival ≤ 1)
    (hEpsilon : 0 < epsilon ∧ epsilon < 1)
    (hMoment : ∀ theta ≥ 0,
      Integrable (fun x => Real.exp (-theta * survivors x / cap)) P ∧
      (∫ x, Real.exp (-theta * survivors x / cap) ∂P) ≤
        cappedMoment rootLength cap survival theta) :
    P.real {x | survivors x ≤ (1 - epsilon) * rootLength * survival} ≤
      cappedFailure rootLength cap survival epsilon :=
  LongIndelLength.capped_lower_tail P survivors hMeas rootLength cap survival epsilon hRoot hCap hSurvival hEpsilon hMoment

/-- Theorem 2, use the integrated generator bound for the unbounded light tail. -/
theorem light_tail_lower_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (survivors : Ω → ℝ) (hMeas : Measurable survivors)
    (rootLength survival epsilon theta : ℝ)
    (hRoot : 0 < rootLength) (hSurvival : 0 < survival ∧ survival ≤ 1)
    (hEpsilon : 0 < epsilon ∧ epsilon < 1) (hTheta : 0 < theta)
    (hIntegrable : Integrable (fun x => Real.exp (-theta * survivors x)) P)
    (hMoment : (∫ x, Real.exp (-theta * survivors x) ∂P) ≤
      Real.exp (-rootLength * theta * survival * (1 - epsilon / 2))) :
    P.real {x | survivors x ≤ (1 - epsilon) * rootLength * survival} ≤
      lightTailFailure rootLength survival epsilon theta :=
  LongIndelLength.light_tail_lower_bound P survivors hMeas rootLength survival epsilon theta hRoot hSurvival hEpsilon hTheta hIntegrable hMoment

/-- Theorem 2, Chebyshev applied to the compensated count, with the
squared-jump calculation supplied as an interface hypothesis. -/
theorem second_moment_lower_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (survivors martingale : Ω → ℝ)
    (hMeas : Measurable survivors) (hMartingale : Measurable martingale)
    (rootLength exposure epsilon integratedSecond : ℝ)
    (hRoot : 0 < rootLength) (hEpsilon : 0 < epsilon)
    (hDrift : ∀ x, rootLength + martingale x ≤ Real.exp exposure * survivors x)
    (hIntegrable : Integrable (fun x => martingale x ^ 2) P)
    (hSecond : (∫ x, martingale x ^ 2 ∂P) ≤
      rootLength * Real.exp (2 * exposure) * integratedSecond) :
    P.real {x | survivors x ≤ (1 - epsilon) * rootLength * Real.exp (-exposure)} ≤
      secondMomentFailure exposure integratedSecond rootLength epsilon :=
  LongIndelLength.second_moment_lower_bound P survivors martingale hMeas hMartingale rootLength exposure epsilon integratedSecond hRoot hEpsilon hDrift hIntegrable hSecond

/-- Theorem 1, the conditional Hoeffding bounds for the actual
pairwise samples enter through the individual bad-event estimates. -/
theorem conditional_error_union {Ω Pair : Type*} [MeasurableSpace Ω] [Fintype Pair]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (wrong toleranceHolds : Set Ω) (bad : Pair → Set Ω)
    (alphabet : ℕ) (coverage tolerance : Pair → ℝ) (entryLimit : ℝ)
    (hBad : ∀ j, MeasurableSet (bad j))
    (hInclusion : wrong ∩ toleranceHolds ⊆ ⋃ j, bad j)
    (hBounds : ∀ j, P.real (bad j) ≤
      2 * (alphabet : ℝ) ^ 2 * Real.exp (-2 * coverage j * (entryLimit - tolerance j) ^ 2)) :
    P.real (wrong ∩ toleranceHolds) ≤
      conditionalFailure alphabet coverage tolerance entryLimit :=
  LongIndelLength.conditional_error_union P wrong toleranceHolds bad alphabet coverage tolerance entryLimit hBad hInclusion hBounds

/-- Equation (7), the stated root-length requirement controls the two errors. -/
theorem root_length_requirement (pairs alphabet : ℕ)
    (rootLength survival exponent entryMargin delta : ℝ)
    (hPairs : 0 < pairs) (hAlphabet : 0 < alphabet)
    (hSurvival : 0 < survival) (hExponent : 0 < exponent)
    (hMargin : 0 < entryMargin) (hDelta : 0 < delta ∧ delta < 1)
    (hLength : lengthNeeded pairs alphabet survival exponent entryMargin delta ≤ rootLength) :
    (pairs : ℝ) * Real.exp (-rootLength * survival * exponent) +
        2 * (pairs : ℝ) * (alphabet : ℝ) ^ 2 *
          Real.exp (-rootLength * survival * entryMargin ^ 2) ≤ delta :=
  LongIndelLength.root_length_requirement pairs alphabet rootLength survival exponent entryMargin delta hPairs hAlphabet hSurvival hExponent hMargin hDelta hLength

end LongIndelLengthChallenge
