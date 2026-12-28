module

public import PointwiseML.Coalescent

@[expose] public section

namespace PointwiseML

noncomputable section

open MeasureTheory Set

/-- With ties assigned to the first candidate, the event on which two-hypothesis
ML selects the second candidate is exactly its support, when it strictly wins
there and has zero density elsewhere. Actual positive-density MSC observations
have no tie in this construction. -/
theorem ml_error_is_support {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Set Ω) (f₀ f₁ : Ω → ℝ)
    (h₀ : ∀ x, 0 ≤ f₀ x)
    (hwin : ∀ x ∈ C, f₀ x < f₁ x)
    (hzero : ∀ x ∉ C, f₁ x = 0) :
    P.real {x | f₀ x < f₁ x} = P.real C := by
  congr 1
  ext x
  constructor
  · intro hx
    by_contra hnot
    have := hzero x hnot
    have := h₀ x
    simp only [Set.mem_ofPred_eq] at hx
    linarith
  · exact hwin x

/-- Generic strict integration bridge. All model-specific strictness is supplied
by the literal JC pruning calculation, not assumed at the marginal level. -/
theorem integral_strict_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f g : Ω → ℝ)
    (hf : Integrable f P) (hg : Integrable g P) (hlt : ∀ x, f x < g x) :
    (∫ x, f x ∂P) < ∫ x, g x ∂P := by
  have hs : Function.support (fun x => g x - f x) = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (sub_pos.mpr (hlt x))
  have hp : 0 < ∫ x, g x - f x ∂P :=
    (integral_pos_iff_support_of_nonneg
      (fun x => (sub_pos.mpr (hlt x)).le) (hg.sub hf)).2 (by rw [hs]; simp)
  rw [integral_sub hg hf] at hp
  linarith

theorem integral_positive_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ)
    (hf : Integrable f P) (hpos : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂P := by
  have hs : Function.support f = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (hpos x)
  exact (integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hf).2
    (by rw [hs]; simp)

/-- Theorem 4.1: integration over a shared genealogy within a locus preserves the
strict constant-alignment comparison, for every positive locus length. -/
theorem constant_locus_likelihood_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (a b c d e : Ω → ℝ) {r : ℝ} {k : ℕ}
    (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x) (hc : ∀ x, 0 < c x)
    (hd : ∀ x, 0 < d x) (he : ∀ x, 0 < e x)
    (hr : 0 < r) (hr1 : r < 1) (hk : k ≠ 0)
    (hnew : Integrable (fun x => constantAlignment
      (r * a x) (r * b x) (r * c x) (r * d x) (e x) k) P)
    (hold : Integrable (fun x => constantAlignment (a x) (b x) (c x) (d x) (e x) k) P) :
    (∫ x, constantAlignment (r * a x) (r * b x) (r * c x) (r * d x) (e x) k ∂P) <
      ∫ x, constantAlignment (a x) (b x) (c x) (d x) (e x) k ∂P := by
  apply integral_strict_of_pointwise P _ _ hnew hold
  intro x
  exact constant_alignment_shift_lt (ha x) (hb x) (hc x) (hd x) (he x) hr hr1 hk

theorem constant_multilocus_likelihood_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    (younger older : ι → ℝ) (hpos : ∀ i, 0 < older i)
    (hlt : ∀ i, older i < younger i) :
    (∏ i, older i) < ∏ i, younger i := by
  classical
  exact Finset.prod_lt_prod_of_nonempty₀ (fun i _ => hpos i)
    (fun i _ => hlt i) Finset.univ_nonempty

/-- Pointwise retention suffices for a linear finite-locus failure bound. -/
theorem conditional_locus_failure_bound {ν L q : ℝ} (k : ℕ)
    (hretain : Real.exp (-ν * L) ≤ q) :
    1 - q ^ k ≤ ν * (k : ℝ) * L := by
  have hp := pow_le_pow_left₀ (Real.exp_pos (-ν * L)).le hretain k
  have he : Real.exp (-ν * L) ^ k = Real.exp (-(ν * (k : ℝ) * L)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [he] at hp
  have hb := Real.add_one_le_exp (-(ν * (k : ℝ) * L))
  linarith

theorem physical_locus_failure_bound {ν a b c d e : ℝ} (k : ℕ)
    (hν : 0 ≤ ν) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    1 - agreement (Real.exp (-ν * a)) (Real.exp (-ν * b))
      (Real.exp (-ν * c)) (Real.exp (-ν * d)) (Real.exp (-ν * e)) ^ k ≤
      ν * (k : ℝ) * (a + b + c + d + e) := by
  exact conditional_locus_failure_bound k (physical_agreement_retention hν ha hb hc hd he)

/-- An integral version requiring no independence among sites within a locus. -/
theorem locus_failure_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L q : Ω → ℝ) (ν : ℝ) (k : ℕ)
    (hL : Integrable L P) (hq : Integrable (fun x => q x ^ k) P)
    (hretain : ∀ x, Real.exp (-ν * L x) ≤ q x) :
    1 - (∫ x, q x ^ k ∂P) ≤ ν * (k : ℝ) * (∫ x, L x ∂P) := by
  have hi : (∫ x, 1 - q x ^ k ∂P) ≤ ∫ x, ν * (k : ℝ) * L x ∂P :=
    integral_mono ((integrable_const (1 : ℝ)).sub hq) (hL.const_mul (ν * (k : ℝ)))
      (fun x => conditional_locus_failure_bound k (hretain x))
  simpa only [integral_sub (integrable_const (1 : ℝ)) hq,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul] using hi

theorem product_failure_le_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1) :
    1 - ∏ i ∈ s, p i ≤ ∑ i ∈ s, (1 - p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs0 : ∀ i ∈ s, 0 ≤ p i := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, p i ≤ 1 := fun i hi => hp1 i (Finset.mem_insert_of_mem hi)
    have hi := ih hs0 hs1
    have hprod := Finset.prod_le_one₀ hs0 hs1
    have ha1 := hp1 a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    nlinarith

/-- Lemma 4.2: finite independent-locus failure is bounded by the sum of the
individual bounds, allowing different finite locus lengths. -/
theorem multilocus_failure_bound {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (k : ι → ℕ) {ν C : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1)
    (hfailure : ∀ i ∈ s, 1 - p i ≤ ν * (k i : ℝ) * C) :
    1 - ∏ i ∈ s, p i ≤ ν * (∑ i ∈ s, (k i : ℝ)) * C := by
  calc
    _ ≤ ∑ i ∈ s, (1 - p i) := product_failure_le_sum s p hp hp1
    _ ≤ ∑ i ∈ s, (ν * (k i : ℝ) * C) := Finset.sum_le_sum hfailure
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- The event-to-risk bridge for any deterministic tie rule: strict superiority
on the constant event forces the ML error into its complement. -/
theorem ml_error_bound_by_nonconstant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : Set Ω) (hC : MeasurableSet C)
    (f₀ f₁ : Ω → ℝ) (hwin : ∀ x ∈ C, f₁ x < f₀ x) :
    P.real {x | f₀ x ≤ f₁ x} ≤ 1 - P.real C := by
  have hsub : {x | f₀ x ≤ f₁ x} ⊆ Cᶜ := by
    intro x hx hxc
    exact (not_le_of_gt (hwin x hxc)) hx
  calc
    _ ≤ P.real Cᶜ := measureReal_mono hsub
    _ = _ := by rw [measureReal_compl hC]; simp

theorem ml_error_zero_on_winning_support {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : Set Ω) (hC : MeasurableSet C)
    (hfull : P.real C = 1) (f₀ f₁ : Ω → ℝ) (hwin : ∀ x ∈ C, f₀ x < f₁ x) :
    P.real {x | f₁ x ≤ f₀ x} = 0 := by
  have h := ml_error_bound_by_nonconstant P C hC f₁ f₀ hwin
  rw [hfull, sub_self] at h
  exact le_antisymm h measureReal_nonneg

theorem ml_error_lower_on_losing_constant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : Set Ω)
    (f₀ f₁ : Ω → ℝ) (hwin : ∀ x ∈ C, f₁ x < f₀ x) :
    P.real C ≤ P.real {x | f₁ x < f₀ x} := by
  exact measureReal_mono (fun x hx => hwin x hx) (measure_ne_top P _)

end
end PointwiseML
