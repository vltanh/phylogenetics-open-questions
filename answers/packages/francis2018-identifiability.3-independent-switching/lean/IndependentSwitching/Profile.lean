module

public import IndependentSwitching.ProfileDefs
public import IndependentSwitching.Lumping

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

open Polynomial

variable {S T I : Type*} [Fintype S] [Fintype T]

theorem fidelity_root {x : ℝ} (hx : 0 < x) (h1 : x < 1) {c : ℕ} (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ^ c = x := by
  obtain ⟨t, ht, htx⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    (f := fun t : ℝ => t ^ c) (continuous_id.pow c).continuousOn
    (show x ∈ Set.Icc ((0:ℝ)^c) ((1:ℝ)^c) by simpa [zero_pow hc.ne'] using And.intro hx.le h1.le)
  change t ^ c = x at htx
  refine ⟨t, ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_, htx⟩
  · rintro rfl
    rw [zero_pow hc.ne'] at htx
    exact hx.ne htx
  · rintro rfl
    rw [one_pow] at htx
    exact h1.ne' htx

theorem pathPoly_eval (d : S → ℕ) (r : ℕ) (x : ℝ) :
    (pathPoly d r).eval x = pathValue d (x ^ r) := by
  simp only [pathPoly, pathValue, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X, pow_mul]

theorem pathPoly_moment (d : S → ℕ) (r : ℕ) (f : ℕ → ℝ) (U : Finset ℕ)
    (hu : ∀ s, r * d s ∈ U) :
    ∑ n ∈ U, (pathPoly d r).coeff n * f n = uniformWeight S * ∑ s, f (r * d s) := by
  simp only [pathPoly, coeff_C_mul, finsetSum_coeff, coeff_X_pow, mul_assoc,
    ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul, hu]

theorem pathPoly_distribution (d : S → ℕ) (e : T → ℕ) {a c : ℕ}
    (h : pathPoly d c = pathPoly e a) (x : ℝ) (f : ℝ → ℝ) :
    uniformWeight S * ∑ s, f ((x ^ c) ^ d s) = uniformWeight T * ∑ t, f ((x ^ a) ^ e t) := by
  let U := Finset.univ.image (fun s => c * d s) ∪ Finset.univ.image (fun t => a * e t)
  have hd (s : S) : c * d s ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have he (t : T) : a * e t ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  simp only [← pow_mul]
  rw [← pathPoly_moment d c (fun n => f (x^n)) U hd, h, pathPoly_moment e a _ U he]

variable [Nonempty S]

theorem pathValue_fixed (d : S → ℕ) {a : ℕ} (h : ∀ s, d s = a) (x : ℝ) :
    pathValue d x = x ^ a := by
  simp [pathValue, h, ← mul_assoc]

theorem pathValue_positive (d : S → ℕ) {x : ℝ} (hx : 0 < x) : 0 < pathValue d x :=
  mul_pos (inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α := S)))
    (Finset.sum_pos (fun s _ => pow_pos hx (d s)) Finset.univ_nonempty)

theorem within_profile {F : I → S → ℕ} {i : I} {a : ℕ} (ha : 0 < a)
    (hi : ∀ s, F i s = a) {x y : ℝ} (h : matchPairs F F x y) : x = y := by
  have he := h.2.2.2.2 i
  rw [pathValue_fixed _ hi, pathValue_fixed _ hi] at he
  exact (pow_left_inj₀ h.1.le h.2.2.1.le ha.ne').mp he

theorem path_variance (d : S → ℕ) (x : ℝ) :
    uniformWeight S * ∑ s, (x ^ d s - pathValue d x)^2 =
      pathValue d (x^2) - (pathValue d x)^2 := by
  have hpow (s : S) : (x ^ d s)^2 = (x^2)^d s := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp only [sub_sq, hpow, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [pathValue]
  linear_combination (uniformWeight S * ∑ s, x ^ d s)^2 * (uniformWeight_mul_card (S := S))

theorem path_square (d : S → ℕ) (x : ℝ) :
    (pathValue d x)^2 ≤ pathValue d (x^2) := by
  rw [← sub_nonneg, ← path_variance]
  exact mul_nonneg (by unfold uniformWeight; positivity)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem path_square_strict (d : S → ℕ) {x : ℝ} (hx : 0 < x) (h1 : x < 1)
    (hne : ¬ ∃ c, ∀ s, d s = c) : (pathValue d x)^2 < pathValue d (x^2) := by
  refine (path_square d x).lt_of_ne ?_
  intro he
  have hw : 0 < uniformWeight S := inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hz : ∑ s, (x ^ d s - pathValue d x)^2 = 0 :=
    (mul_eq_zero.mp ((path_variance d x).trans (sub_eq_zero.mpr he.symm))).resolve_left hw.ne'
  have hl (s : S) : x ^ d s = pathValue d x := by
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz s
      (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  obtain ⟨s⟩ := ‹Nonempty S›
  exact hne ⟨d s, fun t => (pow_right_strictAnti₀ hx h1).injective ((hl t).trans (hl s).symm)⟩

end IndependentSwitching
