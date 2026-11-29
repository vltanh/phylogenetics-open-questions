import RateMoment.Bounds

noncomputable section
open scoped BigOperators

namespace RateMoment

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def toFin (μ : RateLaw ι) : RateLaw (Fin (Fintype.card ι)) where
  weight := fun j => μ.weight ((Fintype.equivFin ι).symm j)
  rate := fun j => μ.rate ((Fintype.equivFin ι).symm j)
  weight_nonneg := fun j => μ.weight_nonneg _
  rate_nonneg := fun j => μ.rate_nonneg _
  total := by rw [Equiv.sum_comp]; exact μ.total
  mean := by rw [Equiv.sum_comp]; exact μ.mean

lemma secondMoment_toFin (μ : RateLaw ι) : secondMoment (toFin μ) = secondMoment μ := by
  simpa [secondMoment, toFin] using
    (Fintype.equivFin ι).symm.sum_comp (fun i => μ.weight i * μ.rate i ^ 2)

lemma correlation_toFin (μ : RateLaw ι) (t : ℝ) :
    correlation (toFin μ) t = correlation μ t := by
  simpa [correlation, toFin] using
    (Fintype.equivFin ι).symm.sum_comp (fun i => μ.weight i * Real.exp (-t * μ.rate i))

lemma positive_toFin (μ : RateLaw ι) (hp : Positive μ) : Positive (toFin μ) := by
  intro i hi
  exact hp _ hi

def unitLaw : RateLaw (Fin 1) where
  weight := fun _ => 1
  rate := fun _ => 1
  weight_nonneg := fun _ => zero_le_one
  rate_nonneg := fun _ => zero_le_one
  total := by norm_num [Fin.sum_univ_succ]
  mean := by norm_num [Fin.sum_univ_succ]

lemma unit_moment : secondMoment unitLaw = 1 := by
  norm_num [secondMoment, unitLaw, Fin.sum_univ_succ]

lemma unit_correlation (t : ℝ) : correlation unitLaw t = Real.exp (-t) := by
  simp [correlation, unitLaw, Fin.sum_univ_succ]

lemma unit_positive : Positive unitLaw := by
  intro i _
  exact zero_lt_one

/-- The extremizer allowing an invariant category: mass 1/M at rate M. -/
def spike (M : ℝ) (hM : 1 ≤ M) : RateLaw (Fin 2) where
  weight := ![1 - 1 / M, 1 / M]
  rate := ![0, M]
  weight_nonneg := by
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
    intro i
    fin_cases i
    · simp only [Matrix.cons_val_zero]
      apply sub_nonneg.mpr
      exact (div_le_iff₀ hMpos).2 (by simpa using hM)
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      positivity
  rate_nonneg := by
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact le_rfl
    · linarith
  total := by norm_num [Fin.sum_univ_succ]
  mean := by
    have hM0 : M ≠ 0 := by linarith
    norm_num [Fin.sum_univ_succ, hM0]

lemma spike_moment {M : ℝ} (hM : 1 ≤ M) : secondMoment (spike M hM) = M := by
  have hM0 : M ≠ 0 := by linarith
  simp [secondMoment, spike, Fin.sum_univ_succ]
  field_simp [hM0]

lemma spike_correlation {M : ℝ} (hM : 1 ≤ M) (t : ℝ) :
    correlation (spike M hM) t = upperEnvelope M t := by
  simp [correlation, spike, upperEnvelope, Fin.sum_univ_succ, mul_comm, div_eq_mul_inv]

theorem spike_slope {M : ℝ} (hM : 1 ≤ M) (t : ℝ) :
    tiltedSlope (spike M hM) t = Real.exp (-M * t) := by
  have hM0 : M ≠ 0 := by linarith
  simp [tiltedSlope, spike, Fin.sum_univ_succ, hM0, mul_comm]

def mixture (μ : RateLaw ι) (ν : RateLaw κ) (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : RateLaw (ι ⊕ κ) where
  weight := Sum.elim (fun i => (1 - θ) * μ.weight i) (fun j => θ * ν.weight j)
  rate := Sum.elim μ.rate ν.rate
  weight_nonneg := by
    intro i
    cases i with
    | inl i => exact mul_nonneg (sub_nonneg.mpr h1) (μ.weight_nonneg i)
    | inr j => exact mul_nonneg h0 (ν.weight_nonneg j)
  rate_nonneg := by
    intro i
    cases i with
    | inl i => exact μ.rate_nonneg i
    | inr j => exact ν.rate_nonneg j
  total := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.mul_sum, ← Finset.mul_sum, μ.total, ν.total]
    ring
  mean := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, μ.mean, ν.mean]
    ring

lemma mixture_moment (μ : RateLaw ι) (ν : RateLaw κ) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    secondMoment (mixture μ ν θ h0 h1) =
      (1 - θ) * secondMoment μ + θ * secondMoment ν := by
  simp [secondMoment, mixture, Fintype.sum_sum_type, mul_assoc, Finset.mul_sum]

lemma mixture_correlation (μ : RateLaw ι) (ν : RateLaw κ) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (t : ℝ) :
    correlation (mixture μ ν θ h0 h1) t =
      (1 - θ) * correlation μ t + θ * correlation ν t := by
  simp [correlation, mixture, Fintype.sum_sum_type, mul_assoc, Finset.mul_sum]

lemma mixture_positive (μ : RateLaw ι) (ν : RateLaw κ) (hμ : Positive μ)
    (hν : Positive ν) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Positive (mixture μ ν θ h0 h1) := by
  intro k hk
  cases k with
  | inl i =>
      apply hμ i
      by_contra hn
      have hz : μ.weight i = 0 := le_antisymm (le_of_not_gt hn) (μ.weight_nonneg i)
      simpa [mixture, hz] using hk
  | inr j =>
      apply hν j
      by_contra hn
      have hz : ν.weight j = 0 := le_antisymm (le_of_not_gt hn) (ν.weight_nonneg j)
      simpa [mixture, hz] using hk

lemma mixture_moment_le (μ : RateLaw ι) (ν : RateLaw κ) {M θ : ℝ}
    (hμ : secondMoment μ ≤ M) (hν : secondMoment ν ≤ M)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    secondMoment (mixture μ ν θ h0 h1) ≤ M := by
  rw [mixture_moment]
  calc
    _ ≤ (1 - θ) * M + θ * M :=
      add_le_add (mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr h1))
        (mul_le_mul_of_nonneg_left hν h0)
    _ = M := by ring

/-- Interpolate two finite laws and return a standard finite indexing. -/
lemma interpolate (μ : RateLaw ι) (ν : RateLaw κ) {M t c : ℝ}
    (hμ : secondMoment μ ≤ M) (hν : secondMoment ν ≤ M)
    (hl : correlation μ t ≤ c) (hu : c ≤ correlation ν t) :
    ∃ (n : ℕ) (ρ : RateLaw (Fin n)), secondMoment ρ ≤ M ∧ correlation ρ t = c ∧
      (Positive μ → Positive ν → Positive ρ) := by
  by_cases heq : correlation μ t = correlation ν t
  · have hc : correlation μ t = c := le_antisymm hl (by simpa [← heq] using hu)
    refine ⟨Fintype.card ι, toFin μ, ?_, ?_, ?_⟩
    · simpa only [secondMoment_toFin] using hμ
    · simpa only [correlation_toFin] using hc
    · intro hp _; exact positive_toFin μ hp
  · have hd : 0 < correlation ν t - correlation μ t := by
      have hle : correlation μ t ≤ correlation ν t := hl.trans hu
      apply sub_pos.mpr
      rcases lt_or_eq_of_le hle with hlt | he
      · exact hlt
      · exact False.elim (heq he)
    let θ : ℝ := (c - correlation μ t) / (correlation ν t - correlation μ t)
    have h0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hl) hd.le
    have h1 : θ ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
    let ρ := mixture μ ν θ h0 h1
    have hc : correlation ρ t = c := by
      dsimp [ρ]
      rw [mixture_correlation]
      dsimp [θ]
      field_simp [hd.ne']
      ring
    refine ⟨Fintype.card (ι ⊕ κ), toFin ρ, ?_, ?_, ?_⟩
    · rw [secondMoment_toFin]
      exact mixture_moment_le μ ν hμ hν h0 h1
    · simpa only [correlation_toFin] using hc
    · intro hp hq
      exact positive_toFin ρ (mixture_positive μ ν hp hq h0 h1)

def positiveRate (M a : ℝ) : ℝ := (M - a) / (1 - a)

def positiveWeight (M a : ℝ) : ℝ := (1 - a) / (positiveRate M a - a)

lemma positiveRate_gt_one {M a : ℝ} (hM : 1 < M) (ha : a < 1) :
    1 < positiveRate M a := by
  unfold positiveRate
  apply (lt_div_iff₀ (by linarith : 0 < 1 - a)).2
  linarith

lemma positiveWeight_bounds {M a : ℝ} (hM : 1 < M) (ha : a < 1) :
    0 < positiveWeight M a ∧ positiveWeight M a < 1 := by
  have hb := positiveRate_gt_one hM ha
  have hd : 0 < positiveRate M a - a := by linarith
  constructor
  · exact div_pos (by linarith) hd
  · exact (div_lt_iff₀ hd).2 (by linarith)

lemma positiveWeight_cancel {M a : ℝ} (hM : 1 < M) (ha : a < 1) :
    positiveWeight M a * (positiveRate M a - a) = 1 - a := by
  have hd : positiveRate M a - a ≠ 0 := by
    have := positiveRate_gt_one hM ha; linarith
  exact div_mul_cancel₀ _ hd

def positiveSpike (M a : ℝ) (hM : 1 < M) (ha0 : 0 < a) (ha1 : a < 1) :
    RateLaw (Fin 2) where
  weight := ![1 - positiveWeight M a, positiveWeight M a]
  rate := ![a, positiveRate M a]
  weight_nonneg := by
    have hq := positiveWeight_bounds hM ha1
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith
  rate_nonneg := by
    have hb := positiveRate_gt_one hM ha1
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith
  total := by norm_num [Fin.sum_univ_succ]
  mean := by
    have hc := positiveWeight_cancel hM ha1
    norm_num [Fin.sum_univ_succ]
    nlinarith

lemma positiveSpike_positive {M a : ℝ} (hM : 1 < M) (ha0 : 0 < a) (ha1 : a < 1) :
    Positive (positiveSpike M a hM ha0 ha1) := by
  have hb := positiveRate_gt_one hM ha1
  intro i _
  fin_cases i <;> simp only [positiveSpike, Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith

theorem positiveSpike_moment {M a : ℝ} (hM : 1 < M) (ha0 : 0 < a) (ha1 : a < 1) :
    secondMoment (positiveSpike M a hM ha0 ha1) = M := by
  have hc := positiveWeight_cancel hM ha1
  have hr : (1 - a) * positiveRate M a = M - a := by
    dsimp [positiveRate]
    field_simp [show 1 - a ≠ 0 by linarith]
  simp only [secondMoment, positiveSpike, Fin.sum_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.sum_univ_zero, add_zero]
  calc
    (1 - positiveWeight M a) * a ^ 2 +
        positiveWeight M a * positiveRate M a ^ 2 =
        a ^ 2 + (positiveWeight M a * (positiveRate M a - a)) * (positiveRate M a + a) := by ring
    _ = a ^ 2 + (1 - a) * (positiveRate M a + a) := by rw [hc]
    _ = M := by nlinarith [hr]

def positiveLaplace (M a t : ℝ) : ℝ :=
  (1 - positiveWeight M a) * Real.exp (-t * a) +
    positiveWeight M a * Real.exp (-t * positiveRate M a)

lemma positiveSpike_correlation {M a : ℝ} (hM : 1 < M) (ha0 : 0 < a)
    (ha1 : a < 1) (t : ℝ) :
    correlation (positiveSpike M a hM ha0 ha1) t = positiveLaplace M a t := by
  simp [correlation, positiveSpike, positiveLaplace, Fin.sum_univ_succ]

lemma positiveLaplace_zero {M : ℝ} (hM : 1 < M) (t : ℝ) :
    positiveLaplace M 0 t = upperEnvelope M t := by
  simp [positiveLaplace, positiveWeight, positiveRate, upperEnvelope, mul_comm, div_eq_mul_inv]

lemma positiveLaplace_continuous {M : ℝ} (hM : 1 < M) (t : ℝ) :
    ContinuousAt (fun a => positiveLaplace M a t) 0 := by
  have hb : ContinuousAt (fun a => positiveRate M a) 0 := by
    exact (continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (by norm_num)
  have hden : positiveRate M 0 - 0 ≠ 0 := by
    simp only [positiveRate, sub_zero, div_one]
    linarith
  have hq : ContinuousAt (fun a => positiveWeight M a) 0 :=
    (continuousAt_const.sub continuousAt_id).div (hb.sub continuousAt_id) hden
  exact ((continuousAt_const.sub hq).mul
      (continuousAt_const.mul continuousAt_id).rexp).add
    (hq.mul (continuousAt_const.mul hb).rexp)

/-- Strictly positive two-rate laws approach the same upper envelope. -/
theorem positive_approaches_upper {M t c : ℝ} (hM : 1 < M)
    (hc : c < upperEnvelope M t) :
    ∃ a : ℝ, ∃ ha0 : 0 < a, ∃ ha1 : a < 1,
      c < correlation (positiveSpike M a hM ha0 ha1) t := by
  obtain ⟨δ, hδ, hh⟩ := Metric.continuousAt_iff.mp
    (positiveLaplace_continuous hM t) ((upperEnvelope M t - c) / 2) (by linarith)
  let a : ℝ := min (δ / 2) (1 / 2)
  have ha0 : 0 < a := lt_min (by linarith) (by norm_num)
  have ha1 : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have had : a < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdist : dist a 0 < δ := by simpa [Real.dist_eq, abs_of_pos ha0] using had
  have h := hh hdist
  rw [Real.dist_eq, positiveLaplace_zero hM t] at h
  obtain ⟨hlo, _⟩ := abs_lt.mp h
  refine ⟨a, ha0, ha1, ?_⟩
  rw [positiveSpike_correlation]
  linarith

end RateMoment
