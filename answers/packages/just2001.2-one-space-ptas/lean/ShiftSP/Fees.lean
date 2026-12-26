module
public import ShiftSP.Words
@[expose] public noncomputable section
namespace ShiftSP
open Finset
open scoped Classical

variable {C A B : Type} [Fintype C] [Fintype A] [Fintype B]

omit [Fintype A] [Fintype B] in
theorem indicator (σ : (C → A) → B) (x y : C → A) :
    unequal (σ x) (σ y) ≤ ∑ c, unequal (x c) (y c) := by
  by_cases e : x = y
  · subst y; simp [unequal]
  have z : ∃ c, x c ≠ y c := Function.ne_iff.mp e
  obtain ⟨c,hc⟩ := z
  refine le_trans ?_ (single_le_sum (f := fun j => unequal (x j) (y j))
    (fun _ _ => nonneg _ _) (mem_univ c))
  unfold unequal
  split_ifs <;> norm_num

theorem validFee (d : C → A → A → ℝ) (M : ℝ) (h : Table d M)
    (σ : (C → A) → B) (w : ℝ) (hw : 0 ≤ w) :
    Valid (extra (vector d) σ w) ((Fintype.card A : ℝ)*M^2 + w^2) := by
  refine ⟨by positivity,?_,?_,?_⟩
  · intro x y
    have iden : rad (extra (vector d) σ w) x y =
        rad (vector d) x y + 2 * unequal (σ x) (σ y) := by
      unfold rad sq
      rw [Fintype.sum_sum_type,← tagNorm]
      rfl
    rw [iden]
    have t := indicator σ x y
    change _ ≤ 4*((vector d).cost x y+w*unequal (σ x) (σ y))
    linarith only [t,divergence d x y,price d M h x y,mul_nonneg hw (nonneg (σ x) (σ y))]
  · intro a y
    have e := changeBound d M h a y
    unfold rad sq at *
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [extra,Sum.elim_inl,Sum.elim_inr,mul_pow,← mul_sum]
    rw [show (∑ b, (tag (σ a) b - tag (σ y) b)^2) =
        ∑ b, (tag (σ y) b - tag (σ a) b)^2 by
      apply sum_congr rfl; intro b _; ring]
    have h1 := sqNonneg (fun k => (vector d).read y k - (vector d).read a k)
    have h2 := sqNonneg (fun b => tag (σ y) b - tag (σ a) b)
    simp only [sq] at h1 h2
    linarith only [e, mul_nonneg (sq_nonneg w) h1,
      mul_nonneg (show 0 ≤ (Fintype.card A : ℝ)*M^2 by positivity) h2]
  · intro x a y
    rw [Fintype.sum_sum_type]
    simp only [extra,Sum.elim_inl,Sum.elim_inr,representation]
    simp only [tag,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    unfold unequal
    split_ifs <;> first | ring1 | grind

end ShiftSP
