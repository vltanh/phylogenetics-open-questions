module

public import FixedTierMixing.LayerDefs
public import FixedTierMixing.Portal

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {N : V → Finset V} {P : Kernel V}
  {μ : V → ℝ} {b : ℝ} {S T : Finset V}

omit [Fintype V] in
lemma reverse_sum (a : V → Finset V) (g : V → ℝ) (pos : ∀ x, 0 ≤ g x)
    (incl : ∀ x ∈ S, a x ⊆ T) (D : ℕ)
    (degree : ∀ y ∈ T, (S.filter fun x => y ∈ a x).card ≤ D) :
    (∑ x ∈ S, ∑ y ∈ a x, g y) ≤ (D : ℝ) * ∑ y ∈ T, g y := by
  have eq (x : V) (hx : x ∈ S) :
      ∑ y ∈ a x, g y = ∑ y ∈ T, if y ∈ a x then g y else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr (incl x hx)]
  rw [sum_congr rfl eq,sum_comm,mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast degree y hy) (pos y)

lemma branch_cost (p : Reversible P μ) (hb : 0 < b) (low : EdgeFloor P μ N b)
    (f : V → ℝ) (c : ℝ) (x : V) (a : Finset V) (sub : a ⊆ N x)
    (k : ℕ) (wide : k ≤ a.card) :
    (k : ℝ) * (b * (f x - c)^2) ≤
      2 * localEnergy P μ f x + 2 * ∑ y ∈ a, b * (f y - c)^2 := by
  have h : (∑ y ∈ a, μ x * P x y * (f y - f x)^2) ≤ localEnergy P μ f x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ a) (fun y _ _ =>
      mul_nonneg (mul_nonneg (p.full x).le (p.pos x y)) (sq_nonneg _))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  calc
    _ ≤ ∑ _y ∈ a, b * (f x - c)^2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast wide) (by positivity)
    _ ≤ _ := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun y hy => ?_
      nlinarith only [mul_nonneg hb.le (sq_nonneg (f x + c - 2*f y)),
        mul_le_mul_of_nonneg_right (low x y (sub hy)) (sq_nonneg (f y - f x))]

omit [Fintype V] in
lemma split_overlap (g : V → ℝ) (pos : ∀ x, 0 ≤ g x) (S T : Finset V) :
    (∑ x ∈ S, g x) ≤ (∑ x ∈ S \ T, g x) + ∑ x ∈ T, g x := by
  rw [← sum_union (show Disjoint (S \ T) T from
    disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)]
  exact sum_le_sum_of_subset_of_nonneg (by
    intro x h
    by_cases hx : x ∈ T
    · exact mem_union_right _ hx
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hx⟩)) (fun x _ _ => pos x)

end FixedTierMixing.Proof
