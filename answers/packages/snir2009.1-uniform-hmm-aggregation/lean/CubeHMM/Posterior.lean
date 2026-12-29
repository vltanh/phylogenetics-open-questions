module

public import CubeHMM.Paths

@[expose] public section

namespace CubeHMM

variable {X : Type*} [Fintype X]

theorem path_nonneg (r : List (Frame X)) {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (x : X) (xs : List X) :
    0 ≤ pathWeight r p x xs := by
  simpa only [path_zero] using path_mono r (p := fun _ => 0) hp x xs

theorem measure_interval (r : List (Frame X)) {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (x : X) (xs : List X) :
    0 ≤ maskPath true r p x xs ∧ maskPath true r p x xs ≤ maskPath false r p x xs := by
  by_cases h : survives r x xs <;> simp [maskPath, h, path_nonneg r hp]

theorem ratio_error (A B K L U : ℝ) (hA : 0 ≤ A) (hB : A ≤ B) (hAK : A ≤ K)
    (hgap : B - A ≤ L - K) (hK : 0 < K) (hKL : K ≤ L) (hLU : L ≤ U) :
    |B / L - A / K| ≤ (U - K) / U := by
  have hL := hK.trans_le hKL
  have hU := hL.trans_le hLU
  have h : |B / L - A / K| ≤ (L - K) / L := by
    rw [abs_le]
    constructor
    · field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hKL) (sub_nonneg.mpr hAK)]
    · field_simp
      nlinarith [mul_nonneg hA (sub_nonneg.mpr hKL)]
  exact h.trans ((div_le_div_iff₀ hL hU).mpr (by nlinarith))

variable [DecidableEq X]

theorem statistic_bounds (r : List (Frame X)) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (g : X → List X → ℝ) (hg : ∀ x xs, 0 ≤ g x xs ∧ g x xs ≤ 1) :
    0 ≤ statistic true g r p ∧ statistic true g r p ≤ retained r p ∧
    statistic true g r p ≤ statistic false g r p ∧
    statistic false g r p - statistic true g r p ≤ full r p - retained r p := by
  have ht : retained r p = ∑ x, ∑ xs ∈ walks r.length, maskPath true r p x xs :=
    (forward_paths true r p).symm
  have hf : full r p = ∑ x, ∑ xs ∈ walks r.length, maskPath false r p x xs :=
    (forward_paths false r p).symm
  rw [ht, hf]
  unfold statistic
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun xs _ =>
      mul_nonneg (measure_interval r hp x xs).1 (hg x xs).1
  · exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun xs _ =>
      mul_le_of_le_one_right (measure_interval r hp x xs).1 (hg x xs).2
  · exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun xs _ =>
      mul_le_mul_of_nonneg_right (measure_interval r hp x xs).2 (hg x xs).1
  · simp only [← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun xs _ =>
      mul_le_of_le_one_right (sub_nonneg.mpr (measure_interval r hp x xs).2) (hg x xs).2

/-- The same posterior certificate covers site marginals and normalized transition counts. -/
theorem posterior_error (r : List (Frame X)) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (g : X → List X → ℝ) (hg : ∀ x xs, 0 ≤ g x xs ∧ g x xs ≤ 1)
    (hk : 0 < retained r p) :
    |statistic false g r p / full r p - statistic true g r p / retained r p| ≤
      (estimate Frame.hi r p - retained r p) / estimate Frame.hi r p := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := statistic_bounds r p hp g hg
  exact ratio_error _ _ _ _ _ h₁ h₃ h₂ h₄ hk (retained_le_full r p hp)
    (beam_interval r p hp).2

end CubeHMM
