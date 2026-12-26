module

public import LongIndelLength.Model

@[expose] public section

namespace LongIndelLengthProof

open LongIndelLength MeasureTheory Finset

/-- Integrate the conditional failure bound over the indel histories. -/
theorem history_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m n : ℕ} (low : Fin m → Set Ω) (long : Fin n → Set Ω)
    (risk : Ω → ℝ) (hi : Integrable risk P) (hr : ∀ ω, risk ω ≤ 1)
    (hLow : ∀ i, MeasurableSet (low i)) (hLong : ∀ i, MeasurableSet (long i))
    (a b c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ i, P.real (low i) ≤ a) (hb : ∀ i, P.real (long i) ≤ b)
    (hcond : ∀ ω, (∀ i, ω ∉ low i) → (∀ j, ω ∉ long j) → risk ω ≤ c) :
    (∫ ω, risk ω ∂P) ≤ m*a + n*b + c := by
  let E := (⋃ i, low i) ∪ (⋃ j, long j)
  have hmeas : MeasurableSet E := (MeasurableSet.iUnion hLow).union
    (MeasurableSet.iUnion hLong)
  have hei : Integrable (E.indicator (1 : Ω → ℝ)) P := (integrable_const _).indicator hmeas
  have he : P.real E ≤ m*a + n*b := by
    apply (measureReal_union_le _ _).trans
    apply add_le_add
    · apply (measureReal_iUnion_fintype_le low).trans
      simpa using sum_le_sum (s := univ) (fun i _ => ha i)
    · apply (measureReal_iUnion_fintype_le long).trans
      simpa using sum_le_sum (s := univ) (fun i _ => hb i)
  have hdom : risk ≤ fun ω => E.indicator (1 : Ω → ℝ) ω + c := by
    intro ω
    dsimp only
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h, Pi.one_apply]
      exact (hr ω).trans (le_add_of_nonneg_right hc)
    · rw [Set.indicator_of_notMem h, zero_add]
      simp [E] at h
      exact hcond ω h.1 h.2
  apply (integral_mono hi (hei.add (integrable_const _)) hdom).trans
  simp only [Pi.add_apply]
  rw [integral_add hei (integrable_const c), integral_indicator_one hmeas,
    integral_const, probReal_univ, one_smul]
  exact add_le_add he le_rfl

private theorem exp_term (a c L δ : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hd : 0 < δ) (h : Real.log (3*a/δ) / c ≤ L) :
    a * Real.exp (-L*c) ≤ δ/3 := by
  rw [div_le_iff₀ hc] at h
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by positivity), div_le_iff₀ hd] at he
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- Sufficient root length with insertion, deletion and search exponents. -/
theorem estimated_length (m n q : ℕ) (hm : 0 < m) (hn : 0 < n) (hq : 0 < q)
    (L b cD cI cS δ : ℝ) (hd : 0 < δ) (hD : 0 < cD) (hI : 0 < cI) (hS : 0 < cS)
    (hL : max (Real.log (3*m/δ)/cD)
      (max (Real.log (3*n*Real.exp b/δ)/cI) (Real.log (6*m*(q:ℝ)^2/δ)/cS)) ≤ L) :
    m * Real.exp (-L*cD) + n * (Real.exp b * Real.exp (-L*cI)) +
      2 * m * (q:ℝ)^2 * Real.exp (-L*cS) ≤ δ := by
  rw [max_le_iff, max_le_iff] at hL
  have h₁ := exp_term m cD L δ (by positivity) hD hd hL.1
  have h₂ := exp_term (n * Real.exp b) cI L δ (by positivity) hI hd
    (by rw [← mul_assoc]; exact hL.2.1)
  have h₃ := exp_term (2*m*(q:ℝ)^2) cS L δ (by positivity) hS hd
    (by convert hL.2.2 using 3; ring)
  linarith

/-- A search size computable from observed word lengths alone. -/
theorem observed_search_size (N M K L : ℕ) (hL : 0 < L)
    (κ : ℝ) (hk : 0 < κ) (hk' : κ < 1)
    (hK : (1-κ/4)*L ≤ K) (hN : K ≤ N) (hM : K ≤ M)
    (hu : (min N M : ℕ) ≤ (1+κ/4)*(L:ℝ)) :
    let T := ⌈(1-κ/2) * (min N M : ℕ)⌉₊
    0 < T ∧ T ≤ K ∧ (1-κ)*L ≤ T := by
  let J : ℝ := (min N M : ℕ)
  have hJ : (1-κ/4)*L ≤ J := hK.trans (by unfold J; exact_mod_cast le_min hN hM)
  have hpos : 0 < 1-κ/2 := by linarith
  have hkL := mul_pos hk (show (0:ℝ) < L by positivity)
  have hsq := mul_nonneg (sq_nonneg κ) (show (0:ℝ) ≤ L by positivity)
  have hl : (1-κ)*L ≤ (1-κ/2)*J := by
    linarith [mul_le_mul_of_nonneg_left hJ hpos.le]
  have hv : (1-κ/2)*J ≤ K := by
    have ht := mul_le_mul_of_nonneg_left (show J ≤ _ from hu) hpos.le
    linarith
  have hp : 0 < (1-κ)*L := mul_pos (by linarith) (by positivity)
  exact ⟨Nat.ceil_pos.mpr (hp.trans_le hl), Nat.ceil_le.mpr hv, hl.trans (Nat.le_ceil _)⟩

end LongIndelLengthProof
