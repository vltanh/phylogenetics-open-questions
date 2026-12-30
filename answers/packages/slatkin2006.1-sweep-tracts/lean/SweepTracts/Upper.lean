module

public import SweepTracts.Scales

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts


open Filter Topology

/-- `thm:window` Inversion of the exponential block estimate. -/
theorem distance_bound (M d α w : ℝ) (n m k B : ℕ) (hN : 2 ≤ (n:ℝ))
    (hB : (B:ℝ) ≤ M * n) (hm : Real.log n ≤ 16*Real.log w*m)
    (ha : 0 < α) (hd : 0 ≤ d) (hw : 1 < w)
    (h : α*(1-1/(n:ℝ))^B ≤ 2*k*Real.exp (-d)^m + α*Real.exp (-2*M)/2) :
    d * Real.log n ≤ 16*Real.log w * Real.log (4*k/(α*Real.exp (-2*M))) := by
  have hz : 0 < α*Real.exp (-2*M) := by positivity
  have he : α*Real.exp (-2*M) ≤ 4*k*Real.exp (-d)^m := by
    linarith only [h,mul_le_mul_of_nonneg_left (depth_bound n M B hN hB) ha.le]
  have hi : Real.exp (m*d) ≤ 4*k/(α*Real.exp (-2*M)) := by
    rw [le_div_iff₀ hz,Real.exp_natCast_mul]
    rw [Real.exp_neg, inv_pow] at he
    have hp := pow_pos (Real.exp_pos d) m
    field_simp at he
    rw [neg_mul]
    linarith only [he]
  have ht := Real.log_le_log (Real.exp_pos _) hi
  rw [Real.log_exp] at ht
  linarith only [mul_le_mul_of_nonneg_left hm hd,
    mul_le_mul_of_nonneg_left ht (Real.log_pos hw).le]

/-- `thm:window` Upper bound of inverse logarithmic order for the threshold distance. -/
theorem logarithmic_upper (w M b α C : ℝ) (k : ℕ)
    (hw : 1 < w) (ha : 0 < α) (hk : 16*Real.log w*b ≤ k)
    (hC : 0 < C) (hC' : w+1 < (w-1)*C) :
    ∃ n₀ : ℕ, ∀ {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
      (B : ℕ) (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) (g : Ω → ℕ → A → Bool) (x y : Ω → A) (d : ℝ),
      let n := Fintype.card A
      n₀ ≤ n → window n w C ≤ B → (B:ℝ) ≤ b * Real.log n → (B:ℝ) ≤ M*n →
      countLaw n B w μ K →
      (∀ o, K o 0 = n → compatible B (g o) ∧ x o ≠ y o ∧
        ∀ c, ∀ i ≤ B, frequency (g o i) c = proportion n c (K o i)) →
      0 ≤ d → α ≤ residualGain B μ K g x y (Real.exp (-d)) (1-1/n) →
      d * Real.log n ≤ 16*Real.log w * Real.log (4*k/(α*Real.exp (-2*M))) := by
  let q := (1-1/w)/2
  have hq : 0 < q := by
    unfold q
    have : 1/w < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith
  let δ := α * Real.exp (-2*M) / 2
  have h₀ := block_parameters w b q δ k hw hq (by unfold δ; positivity) hk
  have h₁ : ∀ᶠ n : ℕ in atTop, max 2 (2*C) ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (h₀.and h₁)
  refine ⟨n₀,?_⟩
  intro Ω A _ _ _ B μ K g x y d n hn' h₁ h₂ h₃ h hg hd hα
  obtain ⟨h₄,h₅⟩ := hn _ hn'
  obtain ⟨hN,hC₀⟩ := max_le_iff.mp h₅
  have hn₀ : 0 < n := Nat.cast_pos.mp (show 0 < (n:ℝ) by linarith)
  have hv : (0:ℝ) < 1-1/n := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith
  have hv' : (1:ℝ)-1/n ≤ 1 := sub_le_self _ (by positivity)
  have hp := fixation n w hn₀ hw C hC hC' hC₀ B h₁
  obtain ⟨m,hm,hm',hR⟩ := h₄ B h₂
  let R := (n:ℝ)^(1/4:ℝ)
  have hs := gain_upper B m k hm (Real.exp (-d)) (1/R) R (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith)) (by unfold R; positivity) (by unfold R; positivity)
    w _ q hw hv hv' μ K g x y hn₀ h hq hp hg
  apply distance_bound M d α w n m k B hN h₃ hm' ha hd hw
  exact le_trans (mul_le_mul_of_nonneg_right hα (pow_pos hv B).le)
    (hs.trans (add_le_add_right hR.le _))

end SweepTracts
