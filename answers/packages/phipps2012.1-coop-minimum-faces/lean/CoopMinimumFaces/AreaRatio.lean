module

public import CoopMinimumFaces.AreaCycle
import Mathlib.Algebra.Order.Ring.Abs

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces.Area
open Finset
noncomputable section
open scoped Classical

variable {I V T : Type} [Fintype I]
variable {s : Equiv.Perm I} {r : I → V} {p : I → V → ℤ}
variable [Fintype T] {f : T → V × V × V}

omit [Fintype I] in
lemma UnitTable.reverse {A : I → I → ℤ} (h : UnitTable s A) (i : I) :
    A (s i) i = 1 := by rw [h.symmetric, h.rim]

omit [Fintype I] in
lemma UnitTable.minor {A : I → I → ℤ} (h : UnitTable s A) (i : I) :
    -2 ≤ mixed s A i (s i) := by
  have e := h.three (s.symm i)
  rw [Equiv.apply_symm_apply] at e
  have f := h.rim (s.symm i)
  rw [Equiv.apply_symm_apply] at f
  unfold mixed
  rw [Equiv.symm_apply_apply, h.rim, f, h.reverse]
  omega

omit [Fintype I] in
lemma UnitTable.minor' {A : I → I → ℤ} (h : UnitTable s A) (i : I) :
    -2 ≤ mixed s A (s i) i := by
  have eq : mixed s A (s i) i = mixed s A i (s i) := by
    unfold mixed
    rw [h.symmetric (s (s i)) (s i), h.symmetric (s.symm (s i)) (s.symm i),
      h.symmetric (s (s i)) (s.symm i), h.symmetric (s.symm (s i)) (s i)]
    ring
  rw [eq]
  exact h.minor i

def dilate (t : ℤ) (D : I → I → ℤ) (i j : I) := t * D i j

lemma scale_area (s : Equiv.Perm I) (t : ℤ) (D : I → I → ℤ) :
    area s (dilate t D) = t^2 * area s D := by
  simp only [area, dilate, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

omit [Fintype I] in
lemma scale_mixed (s : Equiv.Perm I) (t : ℤ) (D : I → I → ℤ) (i j : I) :
    mixed s (dilate t D) i j = t * mixed s D i j := by
  unfold mixed dilate
  ring

omit [Fintype I] in
lemma ratio_entry {A B : I → I → ℤ} (ha : UnitTable s A) (hb : UnitTable s B)
    (u v : ℤ) (hu : 0 ≤ u) (hv : u ≤ v) (hl : ∀ i j, u * B i j ≤ v * A i j)
    (i j : I) :
    -(if j = s i then 2 * (v^2-u^2) else 0) -
     (if j = s.symm i then 2 * (v^2-u^2) else 0) ≤
      (dilate v A i j - dilate u B i j) *
        (mixed s (dilate v A) i j + mixed s (dilate u B) i j) := by
  have hv' : 0 ≤ v := le_trans hu hv
  have w : 0 ≤ 2 * (v^2-u^2) := by nlinarith
  rw [scale_mixed, scale_mixed]
  unfold dilate
  have low (x y : ℤ) (hx : -2 ≤ x) (hy : -2 ≤ y) :
      -(2 * (v^2-u^2)) ≤ (v * 1 - u * 1) * (v*x + u*y) := by
    have e := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hx hv') (mul_le_mul_of_nonneg_left hy hu))
      (sub_nonneg.mpr hv)
    linarith only [e]
  by_cases a : j = s i
  · subst j
    rw [ite_eq_left rfl, ha.rim, hb.rim]
    have := low _ _ (ha.minor i) (hb.minor i)
    split <;> omega
  rw [ite_eq_right a]
  by_cases b : j = s.symm i
  · rw [ite_eq_left b]
    have e : i = s j := by rw [b, Equiv.apply_symm_apply]
    subst i
    rw [ha.reverse, hb.reverse]
    have := low _ _ (ha.minor' j) (hb.minor' j)
    omega
  rw [ite_eq_right b, neg_zero, sub_zero]
  by_cases d : i = j
  · subst j
    simp [ha.diagonal, hb.diagonal]
  have k : s j ≠ i := fun g => b (by rw [← g, Equiv.symm_apply_apply])
  exact mul_nonneg (sub_nonneg.mpr (hl i j))
    (add_nonneg (mul_nonneg hv' (ha.regularity i j d (Ne.symm a) k))
      (mul_nonneg hu (hb.regularity i j d (Ne.symm a) k)))

theorem ratio {A B : I → I → ℤ} (ha : UnitTable s A) (hb : UnitTable s B)
    (u v : ℤ) (hu : 0 ≤ u) (hv : u ≤ v) (hl : ∀ i j, u * B i j ≤ v * A i j) :
    u^2 * (area s B + 2 * (Fintype.card I : ℤ)) ≤
      v^2 * (area s A + 2 * (Fintype.card I : ℤ)) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => ratio_entry ha hb u v hu hv hl i j
  rw [← polarization, scale_area, scale_area] at h
  simp only [sum_sub_distrib, sum_neg_distrib, sum_ite_eq', mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul] at h
  linarith only [h]

theorem density {n : ℕ} (h : DiskData s r f p) {C : I → I → ℤ}
    (hd : UnitTable s (fun i j => p i (r j))) (hc : UnitTable s C)
    (g : IsCycle s C n) (u v : ℤ) (hu : 0 ≤ u) (hv : u ≤ v)
    (hl : ∀ i j, u * C i j ≤ v * p i (r j)) :
    u^2 * n * (2 * (n : ℤ) - 2 - parity n) ≤
      v^2 * (6 * (Fintype.card T : ℤ) + 2 * n) := by
  have e := ratio hd hc u v hu hv hl
  rw [cycle_area g, g.card] at e
  have a := mul_le_mul_of_nonneg_left (estimate h) (sq_nonneg v)
  linarith only [e, a]

lemma lift_estimate (n m i j x y : ℤ) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hx : |n*x-m*i| ≤ n) (hy : |n*y-m*j| ≤ n) :
    m * circ n i j ≤ n * (circ m x y + 2) := by
  have e₁ : m * circ n i j ≤ |m*i-m*j| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hm
  have e₂ : m * circ n i j ≤ n*m - |m*i-m*j| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hm, mul_comm n m, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hm
  have h₁ : |m*i-m*j| ≤ |n*x-n*y| + 2*n := by
    rw [abs_le] at hx hy ⊢
    have t := abs_le.mp (le_refl |n*x-n*y|)
    omega
  have h₂ : |n*x-n*y| ≤ |m*i-m*j| + 2*n := by
    rw [abs_le] at hx hy ⊢
    have t := abs_le.mp (le_refl |m*i-m*j|)
    omega
  rw [← mul_sub n, abs_mul n, abs_of_nonneg hn] at h₁ h₂
  unfold circ at *
  rcases le_total |x-y| (m - |x-y|) with h|h
  · rw [min_eq_left h, mul_add]
    omega
  rw [min_eq_right h, mul_add, mul_sub]
  omega

theorem collar (n m i j x y l : ℤ) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hx : |n*x-m*i| ≤ n) (hy : |n*y-m*j| ≤ n) (hl : circ m x y + 2 ≤ l) :
    m * circ n i j ≤ n * l :=
  le_trans (lift_estimate n m i j x y hn hm hx hy) (mul_le_mul_of_nonneg_left hl hn)

end
end CoopMinimumFaces.Area
