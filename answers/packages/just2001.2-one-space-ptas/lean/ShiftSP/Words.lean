module
public import ShiftSP.Encoding
public import ShiftSP.Approx
@[expose] public noncomputable section
namespace ShiftSP
open Finset
open scoped Classical

variable {C A : Type} [Fintype C] [Fintype A]

theorem tagNorm (a b : A) : ∑ j, (tag a j - tag b j)^2 = 2 * unequal a b := by
  by_cases h : a = b
  · simp [h,unequal]
  have t (j : A) : (tag a j - tag b j)^2 = tag a j + tag b j := by
    by_cases e : a = j
    · subst j; simp [tag,Ne.symm h]
    by_cases f : b = j
    · subst j; simp [tag,h]
    simp [tag,e,f]
  simp_rw [t]
  norm_num [sum_add_distrib,tag,unequal,h]

theorem divergence (d : C → A → A → ℝ) (x y : C → A) :
    rad (vector d) x y = 2*∑ c, unequal (x c) (y c) := by
  unfold rad sq
  rw [Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl (fun c _ => tagNorm (x c) (y c))

omit [Fintype A] in
theorem nonneg (a b : A) : 0 ≤ unequal a b := by
  unfold unequal
  split <;> norm_num

theorem price (d : C → A → A → ℝ) (M : ℝ) (h : Table d M) (x y : C → A) :
    rad (vector d) x y ≤ 2*(vector d).cost x y := by
  rw [divergence]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => h.lower c _ _) (by norm_num)

theorem changeBound (d : C → A → A → ℝ) (M : ℝ) (h : Table d M)
    (a y : C → A) :
    sq ((vector d).change a y) ≤ (Fintype.card A : ℝ)*M^2*rad (vector d) y a := by
  rw [divergence,← mul_assoc,mul_sum]
  unfold sq
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro c _
  by_cases hcy : y c = a c
  · simp [vector,hcy,unequal]
  rw [show unequal (y c) (a c) = 1 by simp [unequal,hcy]]
  have t : ∀ b : A, (d c b (y c) - d c b (a c))^2 ≤ M^2 := by
    intro b
    have f := (nonneg b (a c)).trans (h.lower c _ _)
    have g := (nonneg b (y c)).trans (h.lower c _ _)
    nlinarith [mul_nonneg (show 0 ≤ M+(d c b (y c)-d c b (a c)) by linarith [h.upper c b (a c)])
      (show 0 ≤ M-(d c b (y c)-d c b (a c)) by linarith [h.upper c b (y c)])]
  apply (sum_le_sum (s := univ) (fun b _ => t b)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  linarith [show 0 ≤ (Fintype.card A : ℝ)*M^2 by positivity]

theorem representation (d : C → A → A → ℝ) (x a y : C → A) :
    ∑ k, (vector d).read x k * (vector d).change a y k =
      (vector d).cost x y - (vector d).cost x a := by
  rw [Fintype.sum_prod_type]
  simp [vector,ite_mul,sum_sub_distrib]

theorem validTable (d : C → A → A → ℝ) (M : ℝ) (h : Table d M) :
    Valid (vector d) ((Fintype.card A : ℝ)*M^2) := by
  refine ⟨by positivity,?_,changeBound d M h,representation d⟩
  intro x a
  have z : 0 ≤ rad (vector d) x a := sqNonneg _
  linarith [price d M h x a]

end ShiftSP
