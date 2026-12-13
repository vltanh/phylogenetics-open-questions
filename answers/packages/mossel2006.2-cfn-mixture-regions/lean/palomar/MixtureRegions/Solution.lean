module

public import MixtureRegions.Main

noncomputable section

@[expose] public section

namespace MixtureRegionsChallenge

open MixtureRegions

/-- Section 2, Fourier inversion of the independent edge flips. -/
theorem invert_flips (T : Topology) (q : Rates) (s : Pattern) :
    probability T q s = fourier T q s := by
  exact MixtureRegions.invert_flips T q s

/-- Section 2, the score upper bound by a positive reference law. -/
theorem tangent_upper (D : Distribution) (hD : FullSupport D) (hSum : SumsToOne D)
    (T : Topology) (q m : Rates)
    (hq : FullSupport (probability T q)) (hm : FullSupport (probability T m)) :
    ell D T q ≤ ell D T m +
      (∑ s, D s * probability T q s / probability T m s) - 1 := by
  exact MixtureRegions.tangent_upper D hD hSum T q m hq hm

/-- Lemma 1, the positive center certificate. -/
theorem peak_center_scores :
    High (mixingLaw peakCenter peakCenter) A (-1264/1000) ∧
    High (mixingLaw peakCenter peakCenter) B (-1264/1000) ∧
    ∀ T : Topology, T ≠ A → T ≠ B → Upper (mixingLaw peakCenter peakCenter) T (-1309/1000) := by
  exact MixtureRegions.peak_center_scores

/-- Lemma 1, the negative center certificate. -/
theorem excluded_center_scores :
    High (mixingLaw excludedA excludedB) C (-2567/1000) ∧
    Upper (mixingLaw excludedA excludedB) A (-2619/1000) ∧
    Upper (mixingLaw excludedA excludedB) B (-2619/1000) := by
  exact MixtureRegions.excluded_center_scores

/-- Theorem 2, inclusion in a fourteen-dimensional open box. -/
theorem positive_region (a b : Rates) (ha : Near (1/425) peakCenter a)
    (hb : Near (1/425) peakCenter b) :
    BothBeat (mixingLaw a b) := by
  exact MixtureRegions.positive_region a b ha hb

/-- Theorem 2, exclusion in a fourteen-dimensional open box. -/
theorem negative_region (a b : Rates) (ha : Near (1/800) excludedA a)
    (hb : Near (1/800) excludedB b) :
    ThirdBeats (mixingLaw a b) ∧ ¬BothBeat (mixingLaw a b) := by
  exact MixtureRegions.negative_region a b ha hb

/-- Theorem 3, exact reduction of rational-weight likelihood inequalities to products. -/
theorem rational_separator_iff (D : Distribution) (hD : FullSupport D)
    (hSum : SumsToOne D) (k : Pattern → ℕ) (M : ℕ) (hM : 0 < M)
    (represent : ∀ s, (M : ℝ) * D s = (k s : ℝ)) :
    BothBeat D ↔ PolynomialSeparator k := by
  exact MixtureRegions.rational_separator_iff D hD hSum k M hM represent

end MixtureRegionsChallenge
