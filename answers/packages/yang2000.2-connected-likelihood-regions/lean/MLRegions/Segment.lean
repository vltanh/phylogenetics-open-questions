import MLRegions.Gibbs

namespace MLRegions
open scoped BigOperators
noncomputable section
universe u
variable {ι : Type u}

@[simp] theorem mix_zero (p q : Vector ι) : mix p q 0 = p := by
  funext i
  simp [mix]

@[simp] theorem mix_one (p q : Vector ι) : mix p q 1 = q := by
  funext i
  simp [mix]

@[simp] theorem mix_self (p : Vector ι) (t : ℝ) : mix p p t = p := by
  funext i
  simp only [mix]
  ring

variable [Fintype ι]

theorem mix_probability (p q : Vector ι) (hp : Probability p) (hq : Probability q)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : Probability (mix p q t) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hp.1 i))
      (mul_nonneg ht (hq.1 i))
  · change (∑ i, ((1 - t) * p i + t * q i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2]
    ring

theorem score_mix (p q r : Vector ι) (t : ℝ) :
    Score (mix p q t) r = (1 - t) * Score p r + t * Score q r := by
  unfold Score mix
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem gap_mix (p q r : Vector ι) (t : ℝ) :
    Gap (mix p q t) q r = (1 - t) * Gap p q r + t * Gap q q r := by
  simp only [Gap, score_mix]
  ring

/-- As soon as t is positive, the interpolation has exactly q's support. -/
theorem mix_support (p q : Vector ι) (hp : Probability p) (hq : Probability q)
    (hpq : FiniteAt p q) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (i : ι) :
    0 < mix p q t i ↔ 0 < q i := by
  constructor
  · intro hm
    by_contra hn
    have hq0 : q i = 0 := le_antisymm (le_of_not_gt hn) (hq.1 i)
    have hp0 : p i = 0 := le_antisymm
      (le_of_not_gt (fun hpi => by simpa [hq0] using hpq i hpi)) (hp.1 i)
    simp [mix, hp0, hq0] at hm
  · intro hqi
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht1) (hp.1 i)) (mul_pos ht hqi)

theorem optimal_mix {M : Set (Vector ι)} (hM : ValidModel M)
    {p q : Vector ι} (h : Optimal M p q) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Optimal M (mix p q t) q := by
  by_cases ht0 : t = 0
  · simpa [ht0] using h
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hq := hM q h.2.1
  have hs := mix_support p q h.1 hq h.2.2.1 htp ht1
  refine ⟨mix_probability p q h.1 hq ht ht1, h.2.1,
    (fun i hi => (hs i).mp hi), ?_⟩
  intro r hr hmr
  have hqr : FiniteAt q r := fun i hi => hmr i ((hs i).mpr hi)
  have hpr : FiniteAt p r := fun i hi => hqr i (h.2.2.1 i hi)
  have ha := h.2.2.2 r hr hpr
  have hb := self_score_max q r hq (hM r hr) hqr
  rw [score_mix, score_mix]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left hb ht)

/-- Moving any positive distance toward the fitted distribution removes every
    distinct maximizing distribution, even if the original fit was tied. -/
theorem optimal_mix_strict {M : Set (Vector ι)} (hM : ValidModel M)
    {p q : Vector ι} (h : Optimal M p q) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    StrictOptimal M (mix p q t) q := by
  refine ⟨optimal_mix hM h (le_of_lt ht) ht1, ?_⟩
  intro r hr hne hmr
  have hq := hM q h.2.1
  have hs := mix_support p q h.1 hq h.2.2.1 ht ht1
  have hqr : FiniteAt q r := fun i hi => hmr i ((hs i).mpr hi)
  have hpr : FiniteAt p r := fun i hi => hqr i (h.2.2.1 i hi)
  have ha := h.2.2.2 r hr hpr
  have hb := self_score_strict q r hq (hM r hr) hqr (Ne.symm hne)
  rw [score_mix, score_mix]
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht1))
    (mul_lt_mul_of_pos_left hb ht)

theorem strict_optimum_unique {M : Set (Vector ι)} {p q r : Vector ι}
    (hq : StrictOptimal M p q) (hr : Optimal M p r) : r = q := by
  by_contra hne
  have hs := hq.2 r hr.2.1 hne hr.2.2.1
  have hw := hr.2.2.2 q hq.1.2.1 hq.1.2.2.1
  linarith

/-- Quantitative version for an epsilon-optimal initial fit.  Gap q q r is
    the literal finite KL divergence whenever FiniteAt q r holds. -/
theorem approximate_gap (p q r : Vector ι) (ε t : ℝ)
    (ht1 : t ≤ 1) (hgap : -ε ≤ Gap p q r) :
    t * Gap q q r - (1 - t) * ε ≤ Gap (mix p q t) q r := by
  rw [gap_mix]
  have hw := mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr ht1)
  nlinarith only [hw]

end
end MLRegions
