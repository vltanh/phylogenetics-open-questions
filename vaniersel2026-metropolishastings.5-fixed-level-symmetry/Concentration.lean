module

public import SymmetryFrequency
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

open Filter Topology

namespace SymmetryFrequency

variable {L : ℝ → ℝ} {μ ε : ℝ}

/-- A differentiable cumulant furnishes both exponential tilts, within any allowed
neighbourhood. The left tilt is negative and its slope inequality reverses. -/
theorem choose_tilts (h : HasDerivAt L μ 0) (h0 : L 0 = 0) (he : 0 < ε)
    (P : ℝ → Prop) (hp : ∀ᶠ s in 𝓝 0, P s) :
    (∃ s, 0 < s ∧ P s ∧ L s < s * (μ + ε)) ∧
    (∃ s, s < 0 ∧ P s ∧ L s < s * (μ - ε)) := by
  have hr := h.tendsto_slope_zero_right.eventually (gt_mem_nhds (show μ < μ + ε by linarith))
  have hl := h.tendsto_slope_zero_left.eventually (lt_mem_nhds (show μ - ε < μ by linarith))
  constructor
  · have : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ P s ∧ L s < s * (μ + ε) := by
      filter_upwards [hr, hp.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hp' hs0
      change 0 < s at hs0
      have slope : L s / s < μ + ε := by
        simpa [smul_eq_mul, div_eq_inv_mul, h0] using hs
      exact ⟨hs0, hp', by simpa [mul_comm] using (div_lt_iff₀ hs0).mp slope⟩
    exact this.exists
  · have : ∀ᶠ s in 𝓝[<] (0 : ℝ), s < 0 ∧ P s ∧ L s < s * (μ - ε) := by
      filter_upwards [hl, hp.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hp' hs0
      change s < 0 at hs0
      have slope : μ - ε < L s / s := by
        simpa [smul_eq_mul, div_eq_inv_mul, h0] using hs
      exact ⟨hs0, hp', by simpa [mul_comm] using (lt_div_iff_of_neg hs0).mp slope⟩
    exact this.exists

/-- Finite tilted count with a strict gap in the cumulant exponent. -/
theorem exponential_tail_of_tilt {α : Type*} (items : Finset α) (w X : α → ℝ)
    (hw : ∀ x ∈ items, 0 ≤ w x) {s threshold Ls C : ℝ} (n : ℕ)
    (mgf : ∑ x ∈ items, w x * Real.exp (s * X x) ≤ C * Real.exp (n * Ls)) :
    (∑ x ∈ items with s * (n * threshold) ≤ s * X x, w x) ≤
      C * Real.exp (-(s * threshold - Ls) * n) := by
  have bound := (tilted_count items w X s (n * threshold) hw).trans mgf
  apply (le_div_iff₀ (Real.exp_pos (s * (n * threshold)))).mpr at bound
  calc
    _ ≤ (C * Real.exp (n * Ls)) / Real.exp (s * (n * threshold)) := bound
    _ = _ := by rw [mul_div_assoc, ← Real.exp_sub]; ring_nf

/-- Gaussian/quasi-power coefficient estimates supply the local MGF envelope.
This theorem obtains the two exponential tail bounds for the actual finite count. -/
theorem exponential_concentration {α : ℕ → Type*} (items : ∀ n, Finset (α n))
    (w X : ∀ n, α n → ℝ) (hw : ∀ n x, x ∈ items n → 0 ≤ w n x)
    (h : HasDerivAt L μ 0) (h0 : L 0 = 0) (he : 0 < ε)
    (mgf : ∀ᶠ s in 𝓝 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∑ x ∈ items n, w n x * Real.exp (s * X n x) ≤ C * Real.exp (n * L s)) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      (∑ x ∈ (items n).filter (fun x => n * (μ + ε) ≤ X n x), w n x) +
      (∑ x ∈ (items n).filter (fun x => X n x ≤ n * (μ - ε)), w n x) ≤
      C * Real.exp (-c * n) := by
  obtain ⟨⟨p, hp, ⟨A, hA, bp⟩, gap₁⟩, ⟨m, hm, ⟨B, hB, bm⟩, gap₂⟩⟩ :=
    choose_tilts h h0 he _ mgf
  let c := min (p * (μ + ε) - L p) (m * (μ - ε) - L m)
  refine ⟨c, lt_min (sub_pos.mpr gap₁) (sub_pos.mpr gap₂), A + B, add_pos hA hB, ?_⟩
  filter_upwards [bp, bm] with n en₁ en₂
  have ep := exponential_tail_of_tilt (items n) (w n) (X n) (hw n)
    (threshold := μ + ε) n en₁
  have em := exponential_tail_of_tilt (items n) (w n) (X n) (hw n)
    (threshold := μ - ε) n en₂
  simp only [mul_le_mul_iff_right₀ hp] at ep
  simp only [mul_le_mul_left_of_neg hm] at em
  have hn : 0 ≤ (n : ℝ) := by positivity
  have ec₁ : -(p * (μ + ε) - L p) * n ≤ -c * n :=
    mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hn
  have ec₂ : -(m * (μ - ε) - L m) * n ≤ -c * n :=
    mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hn
  rw [add_mul]
  exact add_le_add (ep.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ec₁) hA.le))
    (em.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ec₂) hB.le))

/-- The smooth implicit-schema coefficient estimate gives a convergent normalized MGF.
This version needs only that limit and differentiability of its exponent. -/
theorem concentration_from_transfer {α : ℕ → Type*} (items : ∀ n, Finset (α n))
    (w X : ∀ n, α n → ℝ) (hw : ∀ n x, x ∈ items n → 0 ≤ w n x)
    (h : HasDerivAt L μ 0) (h0 : L 0 = 0) (he : 0 < ε)
    (transfer : ∀ᶠ s in 𝓝 0, ∃ a : ℝ, 0 ≤ a ∧
      Tendsto (fun n : ℕ => (∑ x ∈ items n, w n x * Real.exp (s * X n x)) /
        Real.exp (n * L s)) atTop (𝓝 a)) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      (∑ x ∈ (items n).filter (fun x => n * (μ + ε) ≤ X n x), w n x) +
      (∑ x ∈ (items n).filter (fun x => X n x ≤ n * (μ - ε)), w n x) ≤
      C * Real.exp (-c * n) := by
  apply exponential_concentration items w X hw h h0 he
  filter_upwards [transfer] with s hs
  obtain ⟨a, ha, ht⟩ := hs
  refine ⟨a+1, by linarith, ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (show a < a+1 by linarith))] with n hn
  exact ((div_lt_iff₀ (Real.exp_pos _)).mp hn).le

/-- Differentiation at the characteristic point cancels the derivative of the critical
argument. Here the marker picks the unique crossed-cherry head of arity two. -/
theorem crossed_critical_derivative {τ H : ℝ → ℝ} {d : ℝ}
    (t : HasDerivAt τ d 0) (head : HasDerivAt H 1 (τ 0)) :
    HasDerivAt (fun s => τ s - H (τ s) - (Real.exp s - 1) * (τ s)^2 / 2)
      (-(τ 0)^2 / 2) 0 := by
  have base := t.sub (head.comp 0 t)
  have weight := ((Real.hasDerivAt_exp 0).sub_const 1).mul (t.pow 2)
  convert base.sub (weight.div_const 2) using 1
  · rfl
  · simp [neg_div]

theorem log_radius_derivative {ρ : ℝ → ℝ} {m : ℝ} (hp : 0 < ρ 0)
    (hd : HasDerivAt ρ (-m) 0) :
    HasDerivAt (fun s => Real.log (ρ 0) - Real.log (ρ s)) (m / ρ 0) 0 := by
  convert (hd.log hp.ne').const_sub (Real.log (ρ 0)) using 1
  ring

/-- Square-root transfer for the two counting series yields the exact prefactor
and the exponential base of the rigidity probability. The shared scale is n^(3/2). -/
theorem rigidity_asymptotic {all rigid scale : ℕ → ℝ} {ρ ρR K KR : ℝ}
    (hp : 0 < ρ) (hR : 0 < ρR) (hK : K ≠ 0) (hs : ∀ n, scale n ≠ 0)
    (ta : Tendsto (fun n => all n * scale n * ρ^n) atTop (𝓝 K))
    (tr : Tendsto (fun n => rigid n * scale n * ρR^n) atTop (𝓝 KR)) :
    Tendsto (fun n => (rigid n / all n) / (ρ / ρR)^n) atTop (𝓝 (KR/K)) := by
  apply (tr.div ta hK).congr
  intro n
  simp only [Pi.div_apply, div_pow]
  by_cases hz : all n = 0
  · simp [hz]
  · field_simp [hs n, hp.ne', hR.ne', hz]

end SymmetryFrequency
