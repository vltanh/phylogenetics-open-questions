import KernelCalibration.Eigenvalues
import KernelCalibration.KrawtchoukOne

namespace KernelCalibration
open scoped BigOperators

theorem curve_one {k : ℕ} (A : Fin (k+1) → ℝ) : curve A 1 = 0 := by simp [curve]

theorem curve_antitone {k : ℕ} (A : Fin (k+1) → ℝ) (hA : ∀ r, 0 ≤ A r)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hrs : ρ ≤ σ) : curve A σ ≤ curve A ρ := by
  unfold curve
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro r _
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hρ hrs _) _) (hA r)

theorem curve_linear_gap {k : ℕ} (hk : 0 < k) (A : Fin (k+1) → ℝ)
    (hA : ∀ r, 0 ≤ A r) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hrs : ρ ≤ σ) :
    2 * A ⟨1, by omega⟩ * (σ - ρ) ≤ curve A ρ - curve A σ := by
  let one : Fin (k+1) := ⟨1, by omega⟩
  have nonneg (r : Fin (k+1)) : 0 ≤ A r * (σ ^ r.val - ρ ^ r.val) := by
    exact mul_nonneg (hA r) (sub_nonneg.mpr (pow_le_pow_left₀ hρ hrs _))
  have bound := Finset.single_le_sum (fun r _ => nonneg r) (Finset.mem_univ one)
  have he : curve A ρ - curve A σ =
      2 * ∑ r : Fin (k+1), A r * (σ ^ r.val - ρ ^ r.val) := by
    unfold curve
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)
  simpa [one, mul_assoc] using hh

theorem curve_strict {k : ℕ} (hk : 0 < k) (A : Fin (k+1) → ℝ)
    (hA : ∀ r, 0 ≤ A r) (h1 : 0 < A ⟨1, by omega⟩)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hrs : ρ < σ) : curve A σ < curve A ρ := by
  have hh := curve_linear_gap hk A hA hρ (le_of_lt hrs)
  have hp : 0 < 2 * A ⟨1, by omega⟩ * (σ-ρ) := by positivity
  linarith

theorem curve_inverse_error {k : ℕ} (hk : 0 < k) (A : Fin (k+1) → ℝ)
    (hA : ∀ r, 0 ≤ A r) (h1 : 0 < A ⟨1, by omega⟩)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    |ρ - σ| ≤ |curve A ρ - curve A σ| / (2 * A ⟨1, by omega⟩) := by
  have hd : 0 < 2 * A ⟨1, by omega⟩ := by positivity
  apply (le_div_iff₀ hd).mpr
  rcases le_total ρ σ with hrs | hsr
  · have hh := curve_linear_gap hk A hA hρ hrs
    have hm := curve_antitone A hA hρ hrs
    rw [abs_of_nonpos (sub_nonpos.mpr hrs), abs_of_nonneg (sub_nonneg.mpr hm)]
    nlinarith
  · have hh := curve_linear_gap hk A hA hσ hsr
    have hm := curve_antitone A hA hσ hsr
    rw [abs_of_nonneg (sub_nonneg.mpr hsr), abs_of_nonpos (sub_nonpos.mpr hm)]
    nlinarith

theorem mismatch_weight_one (k r N : ℕ) :
    mismatchWeight k r N 1 =
      (N : ℝ) / mass k * k * 3 * (3^r * ((k-1).choose r : ℝ))^2 := by
  rw [mismatch_weight_closed, krawtchouk_weight_one]
  simp

theorem mismatch_weight_one_pos (k r N : ℕ) (hr : r < k) (hN : 0 < N) :
    0 < mismatchWeight k r N 1 := by
  rw [mismatch_weight_closed]
  have hk : 0 < k := by omega
  have hl := krawtchouk_weight_one_pos k r hr
  have hm := mass_pos k
  simp only [Nat.choose_one_right, pow_one]
  positivity

theorem mismatch_strict {L k : ℕ} (h : k ≤ L) (r : ℕ) (hr : r < k)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hrs : ρ < σ) :
    convolutionMoment h (ball r) σ < convolutionMoment h (ball r) ρ := by
  rw [mismatch_polynomial, mismatch_polynomial]
  apply curve_strict (by omega)
  · intro j
    exact mismatch_weight_nonnegative _ _ _ _
  · exact mismatch_weight_one_pos _ _ _ hr (by omega)
  · exact hρ
  · exact hrs

theorem curve_inverse_exists {k : ℕ} (A : Fin (k+1) → ℝ)
    (hA : ∀ r, 0 ≤ A r) (D : ℝ) (hD0 : 0 ≤ D) (hD1 : D ≤ curve A 0) :
    ∃ ρ ∈ Set.Icc (0:ℝ) 1, curve A ρ = D := by
  have hc : Continuous (curve A) := by unfold curve; fun_prop
  have himage := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
  have hD : D ∈ Set.Icc (curve A 1) (curve A 0) := by
    simpa [curve_one] using And.intro hD0 hD1
  obtain ⟨ρ, hρ, heq⟩ := himage hD
  exact ⟨ρ, hρ, heq⟩

theorem refine_brackets {k : ℕ} (hk : 0 < k) (A : Fin (k+1) → ℝ)
    (hA : ∀ r, 0 ≤ A r) (h1 : 0 < A ⟨1, by omega⟩)
    (D lo hi ρ : ℝ) (hlo : 0 ≤ lo) (hlr : lo ≤ ρ) (hrh : ρ ≤ hi)
    (heq : curve A ρ = D) :
    (refineBracket A D (lo,hi)).1 ≤ ρ ∧ ρ ≤ (refineBracket A D (lo,hi)).2 := by
  have hlh : lo ≤ hi := hlr.trans hrh
  have hmid : 0 ≤ (lo+hi)/2 := by linarith
  unfold refineBracket
  dsimp
  split_ifs with hd
  · constructor
    · by_contra hbad
      have hh := curve_strict hk A hA h1 (hlo.trans hlr) (lt_of_not_ge hbad)
      rw [heq] at hh
      linarith
    · exact hrh
  · constructor
    · exact hlr
    · by_contra hbad
      have hh := curve_antitone A hA hmid (le_of_lt (lt_of_not_ge hbad))
      rw [heq] at hh
      exact hd hh

theorem refine_width {k : ℕ} (A : Fin (k+1) → ℝ) (D lo hi : ℝ) :
    (refineBracket A D (lo,hi)).2 - (refineBracket A D (lo,hi)).1 = (hi-lo)/2 := by
  unfold refineBracket
  split_ifs <;> dsimp <;> ring

theorem bisect_brackets {k : ℕ} (hk : 0 < k) (A : Fin (k+1) → ℝ)
    (hA : ∀ r, 0 ≤ A r) (h1 : 0 < A ⟨1, by omega⟩)
    (D ρ : ℝ) (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (heq : curve A ρ = D) (n : ℕ) :
    0 ≤ (bisect A D n).1 ∧ (bisect A D n).1 ≤ ρ ∧
      ρ ≤ (bisect A D n).2 ∧ (bisect A D n).2 ≤ 1 := by
  induction n with
  | zero => simpa [bisect] using And.intro (by norm_num : (0:ℝ) ≤ 0)
      (And.intro hρ.1 (And.intro hρ.2 (by norm_num : (1:ℝ) ≤ 1)))
  | succ n ih =>
    have hb := refine_brackets hk A hA h1 D (bisect A D n).1 (bisect A D n).2
      ρ ih.1 ih.2.1 ih.2.2.1 heq
    have hlh : (bisect A D n).1 ≤ (bisect A D n).2 := ih.2.1.trans ih.2.2.1
    change 0 ≤ (refineBracket A D (bisect A D n)).1 ∧ _
    refine ⟨?_, hb.1, hb.2, ?_⟩
    · unfold refineBracket
      split_ifs <;> dsimp <;> linarith [ih.1]
    · unfold refineBracket
      split_ifs <;> dsimp <;> linarith [ih.2.2.2]

theorem bisect_width {k : ℕ} (A : Fin (k+1) → ℝ) (D : ℝ) (n : ℕ) :
    (bisect A D n).2 - (bisect A D n).1 = (1:ℝ) / 2^n := by
  induction n with
  | zero => norm_num [bisect]
  | succ n ih =>
    change (refineBracket A D (bisect A D n)).2 -
      (refineBracket A D (bisect A D n)).1 = _
    rw [show bisect A D n = ((bisect A D n).1, (bisect A D n).2) from rfl,
      refine_width, ih, pow_succ]
    ring

end KernelCalibration
