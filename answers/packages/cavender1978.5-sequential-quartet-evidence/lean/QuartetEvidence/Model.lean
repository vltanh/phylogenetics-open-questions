import QuartetEvidence.Defs

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

noncomputable section

namespace QuartetEvidence

/-- The finite independent-edge experiment, not an assumed moment model. -/
theorem raw_eq_fourier (a b c d t : ℝ) (x : Pattern) :
    rawPatternMass a b c d t x = fourierMass (spectrum12 a b c d t) x := by
  rcases x with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;>
    norm_num [rawPatternMass, Fintype.sum_prod_type, Fintype.univ_bool,
      edgePattern, edgeMass, flipMass, fourierMass, spectrum12, spin] <;> ring

theorem raw13_eq_fourier (a b c d t : ℝ) (x : Pattern) :
    rawPatternMass a c b d t (x.2.1, x.1, x.2.2) =
      fourierMass (spectrum13 a b c d t) x := by
  rw [raw_eq_fourier]
  simp only [fourierMass, spectrum12, spectrum13]
  ring

theorem raw14_eq_fourier (a b c d t : ℝ) (x : Pattern) :
    rawPatternMass a d b c t (x.2.2, x.1, x.2.1) =
      fourierMass (spectrum14 a b c d t) x := by
  rw [raw_eq_fourier]
  simp only [fourierMass, spectrum12, spectrum14]
  ring

theorem contrast_ternary (x y : Pattern) :
    contrast x y = -1 ∨ contrast x y = 0 ∨ contrast x y = 1 := by
  rcases x with ⟨x2, x3, x4⟩
  rcases y with ⟨y2, y3, y4⟩
  cases x2 <;> cases x3 <;> cases x4 <;>
    cases y2 <;> cases y3 <;> cases y4 <;>
    norm_num [contrast, spin]

/-- These three identities are polynomial identities for all real spectra. -/
theorem observed_plus (q : Spectrum) :
    observedProb q .plus =
      (1 + q.q1234^2 - q.q14^2 - q.q23^2 +
        2 * (q.q12 * q.q34 - q.q13 * q.q24)) / 8 := by
  rcases q with ⟨q12, q13, q14, q23, q24, q34, q4⟩
  norm_num [observedProb, Fintype.sum_prod_type, Fintype.univ_bool,
    score, contrast, spin, fourierMass]
  ring

theorem observed_minus (q : Spectrum) :
    observedProb q .minus =
      (1 + q.q1234^2 - q.q14^2 - q.q23^2 -
        2 * (q.q12 * q.q34 - q.q13 * q.q24)) / 8 := by
  rcases q with ⟨q12, q13, q14, q23, q24, q34, q4⟩
  norm_num [observedProb, Fintype.sum_prod_type, Fintype.univ_bool,
    score, contrast, spin, fourierMass]
  ring

theorem observed_zero (q : Spectrum) :
    observedProb q .zero =
      1 - (1 + q.q1234^2 - q.q14^2 - q.q23^2) / 4 := by
  rcases q with ⟨q12, q13, q14, q23, q24, q34, q4⟩
  norm_num [observedProb, Fintype.sum_prod_type, Fintype.univ_bool,
    score, contrast, spin, fourierMass]
  ring

theorem observed_correct_split (a b c d t : ℝ) :
    observedLaw (spectrum12 a b c d t) = alternativeLaw (a*d) (b*c) (t^2) := by
  apply Triple.ext <;>
    simp only [observedLaw, alternativeLaw, nullLaw, spectrum12,
      observed_plus, observed_minus, observed_zero] <;> ring

theorem observed_wrong_split (a b c d t : ℝ) :
    observedLaw (spectrum13 a b c d t) = nullLaw (a*d) (b*c) (t^2) := by
  apply Triple.ext <;>
    simp only [observedLaw, nullLaw, spectrum13,
      observed_plus, observed_minus, observed_zero] <;> ring

theorem observed_third_split (a b c d t : ℝ) :
    observedLaw (spectrum14 a b c d t) = nullLaw (a*d) (b*c) 1 := by
  apply Triple.ext <;>
    simp only [observedLaw, nullLaw, spectrum14,
      observed_plus, observed_minus, observed_zero] <;> ring

theorem signal_formula (a b c d t : ℝ) :
    (observedLaw (spectrum12 a b c d t)).plus -
      (observedLaw (spectrum12 a b c d t)).minus = a*b*c*d*(1-t^2)/2 := by
  simp only [observedLaw, observed_plus, observed_minus, spectrum12]
  ring

theorem activity_formula (a b c d t : ℝ) :
    (observedLaw (spectrum12 a b c d t)).plus +
      (observedLaw (spectrum12 a b c d t)).minus =
        (1 + (a*b*c*d)^2 - (a*d*t)^2 - (b*c*t)^2)/4 := by
  simp only [observedLaw, observed_plus, observed_minus, spectrum12]
  ring

end QuartetEvidence
