import HoldoutCertificate.Defs

noncomputable section

set_option autoImplicit false

namespace HoldoutCertificateChallenge

open HoldoutCertificate

open scoped BigOperators

/-- Radius containing every global inner minimizer. -/
theorem minimizerRadius {d nt : ℕ} (training : Fin nt → AlignmentExample d)
    (c w z : Vec d) (minimumPenalty : ℝ)
    (hpos : 0 < minimumPenalty) (hmin : ∀ j, minimumPenalty ≤ c j)
    (hw : Minimizer (objective training c) w) :
    euclideanNorm w ≤ radius training z minimumPenalty := by
  sorry

/-- Odds bound on the path mass excluded by the annotation. -/
theorem excludedMass {d : ℕ} («example» : AlignmentExample d)
    (width : Widths «example») (R : ℝ) (w : Vec d)
    (hR : 0 ≤ R) (hw : euclideanNorm w ≤ R) :
    1 - partition «example» «example».allowed w / partition «example» Finset.univ w ≤
      badMassUpper width R := by
  sorry

/-- Directional training curvature bound from the conditional covariance. -/
theorem lossCurvature {d nt : ℕ} (training : Fin nt → AlignmentExample d)
    (width : ∀ i, Widths (training i)) (R : ℝ) (w v : Vec d)
    (hR : 0 ≤ R) (hw : euclideanNorm w ≤ R) :
    -(∑ j, negativeCurvature width R j * (v j)^2) ≤
      second (totalLoss training) w v := by
  sorry

/-- Global two-sided directional curvature for the validation objective. -/
theorem validationCurvature {d nh : ℕ} (holdout : Fin nh → AlignmentExample d)
    (width : ∀ i, Widths (holdout i)) (w v : Vec d) :
    |second (totalLoss holdout) w v| ≤
      ∑ j, holdoutCurvature width j * (v j)^2 := by
  sorry

/-- Every penalty in the box has a unique inner minimizer in the same score enclosure. -/
theorem uniformHoldoutEnclosure {d nt nh : ℕ}
    (training : Fin nt → AlignmentExample d) (holdout : Fin nh → AlignmentExample d)
    (trainWidth : ∀ i, Widths (training i)) (holdWidth : ∀ i, Widths (holdout i))
    (anchor lower upper : Vec d) (minimumPenalty K : ℝ)
    (hpenalty : 0 < minimumPenalty) (hmin : ∀ j, minimumPenalty ≤ lower j)
    (hcurvature : ∀ j, 0 < lowerCurvature trainWidth anchor lower minimumPenalty j)
    (hK : ∀ j, holdoutCurvature holdWidth j /
      lowerCurvature trainWidth anchor lower minimumPenalty j ≤ K) :
    ∀ c : Vec d, (∀ j, lower j ≤ c j ∧ c j ≤ upper j) →
      let M := lowerCurvature trainWidth anchor lower minimumPenalty
      let rho := dualNorm M (residualEnvelope training anchor lower upper)
      ∃ w : Vec d, Minimizer (objective training c) w ∧
        (∀ other, Minimizer (objective training c) other → other = w) ∧
        scaledNorm M (sub w anchor) ≤ rho ∧
        |totalLoss holdout w - totalLoss holdout anchor| ≤ outerError holdout anchor M rho K := by
  sorry

/-- A cover whose intervals all have width at most epsilon bounds validation regret. -/
theorem certifiedCover {P : Type} {k : ℕ}
    (box : Fin k → Set P) (domain : Set P) (score : P → ℝ)
    (lo hi : Fin k → ℝ) (epsilon : ℝ) (chosen : Fin k) (candidate : P)
    (hcover : ∀ x ∈ domain, ∃ j, x ∈ box j)
    (hinterval : ∀ j x, x ∈ box j → lo j ≤ score x ∧ score x ≤ hi j)
    (hwidth : ∀ j, hi j - lo j ≤ epsilon)
    (hchoose : ∀ j, hi chosen ≤ hi j) (hmem : candidate ∈ box chosen) :
    ∀ x ∈ domain, score candidate ≤ score x + epsilon := by
  sorry

end HoldoutCertificateChallenge
