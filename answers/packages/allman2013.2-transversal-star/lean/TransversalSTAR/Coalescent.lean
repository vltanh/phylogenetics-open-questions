module

public import TransversalSTAR.Defs

@[expose] public section
namespace TransversalSTAR

/-- A tagged lineage participates with probability 2/k. A tagged pair
merges first with probability 2/(k(k-1)). -/
theorem root_first_merger (k : ℕ) :
    (rootMoments (k+2)).1 =
      (2/(k+2 : ℝ))*((rootMoments (k+1)).1 + 1) +
      (1-2/(k+2 : ℝ))*(rootMoments (k+1)).1 ∧
    (rootMoments (k+2)).2 =
      (2/((k+2 : ℝ)*(k+1 : ℝ)))*(rootMoments (k+1)).1 +
      (1-2/((k+2 : ℝ)*(k+1 : ℝ)))*(rootMoments (k+1)).2 := by
  rw [rootMoments]
  constructor <;> dsimp only <;> ring

theorem lineage_masses (x : ℝ) (hx : 0 < x) (hlt : x < 1) :
    let two := 3*(x-x^3)/2
    let one := 1-x^3-two
    0 < x^3 ∧ 0 < two ∧ 0 < one ∧ one + two + x^3 = 1 := by
  dsimp only
  have ha : 0 < 1-x := sub_pos.mpr hlt
  refine ⟨by positivity, ?_, ?_, by ring⟩
  · rw [show x-x^3 = x*(1-x)*(1+x) by ring]
    positivity
  · rw [show 1-x^3-3*(x-x^3)/2 = (1-x)^2*(2+x)/2 by ring]
    positivity

theorem single_pair_contrasts (x : ℝ) :
    oneDistance x ordinaryPair = oneDistance x otherPair ∧
    oneDistance x acrossPair - oneDistance x ordinaryPair = 2 * (1-x) * (x+3) / 3 := by
  constructor <;> norm_num [oneDistance, ordinaryMean, ordinaryPair, otherPair, acrossPair,
    rootMoments] <;> ring

theorem duplicated_pair_contrast (x u : ℝ) :
    fullDistance x u otherPair otherPair - fullDistance x u ordinaryPair extraPair =
      u * (1-x)^2 * (5*x^2 + 6*x + 12) / 18 := by
  norm_num [fullDistance, extraMean, ordinaryMean, ordinaryPair, otherPair, extraPair, rootMoments]
  ring

theorem mean_scalar_obstruction (x u : ℝ) (hx : 0 < x) (hlt : x < 1) (hu : 0 < u) :
    ¬∃ w c : ℝ,
      w * fullDistance x u ordinaryPair extraPair + c = oneDistance x ordinaryPair ∧
      w * fullDistance x u otherPair otherPair + c = oneDistance x otherPair ∧
      w * fullDistance x u acrossPair acrossPair + c = oneDistance x acrossPair := by
  obtain ⟨heq, hgap⟩ := single_pair_contrasts x
  have h := duplicated_pair_contrast x u
  have hd : 0 < 1-x := sub_pos.mpr hlt
  have hab : 0 < fullDistance x u otherPair otherPair -
      fullDistance x u ordinaryPair extraPair := by
    rw [h]
    positivity
  have hac : 0 < oneDistance x acrossPair - oneDistance x ordinaryPair := by
    rw [hgap]
    positivity
  rintro ⟨w,c,h1,h2,h3⟩
  have hz : w * (fullDistance x u otherPair otherPair -
      fullDistance x u ordinaryPair extraPair) = 0 := by
    rw [mul_sub]
    linarith
  have hw := (mul_eq_zero.mp hz).resolve_right hab.ne'
  rw [hw] at h1 h3
  linarith

end TransversalSTAR
