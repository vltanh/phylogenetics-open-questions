module

public import SweepTracts.Refresh
public import SweepTracts.NeutralDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

theorem mean_replace (w v : I → A → ℝ) (i : I) (hw : ∑ a, w i a = 1)
    (h : ∀ j, j ≠ i → w j = v j)
    (f : (I → A) → ℝ) :
    mean (productLaw v) f =
      mean (productLaw w) (fun x => ∑ a, v i a * f (Function.update x i a)) := by
  let K (x y : I → A) := ∑ a, if Function.update x i a = y then w i a else 0
  have hm (x : I → A) : (∑ y, K x y) = 1 := by
    unfold K
    rw [Finset.sum_comm]
    simp [hw]
  let L (x y : I → A) := ∑ a, if Function.update x i a = y then v i a else 0
  have hu (x : I → A) : (∑ y, L x y * f y) = ∑ a, v i a * f (Function.update x i a) := by
    unfold L
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  have hb (x y : I → A) : productLaw w x * L x y = productLaw v y * K y x :=
    row_replace_balance w v x y i h
  simp only [mean, ← hu, Finset.mul_sum, ← mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [hb _ y, ← Finset.sum_mul, ← Finset.mul_sum, hm, mul_one]

theorem mean_update (w : I → A → ℝ) (i : I) (hw : ∑ a, w i a = 1)
    (f : (I → A) → ℝ) :
    mean (productLaw w) f =
      mean (productLaw w) (fun x => ∑ a, w i a * f (Function.update x i a)) := by
  exact mean_replace w w i hw (fun _ _ => rfl) f

theorem marginal (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (i : I) (f : A → ℝ) :
    mean (productLaw w) (fun x => f (x i)) = ∑ a, w i a * f a := by
  rw [mean_update w i (hw i)]
  simp only [Function.update_self, mean, ← Finset.sum_mul, product_mass w hw, one_mul]

theorem marginal_pair (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (i j : I) (hij : i ≠ j) (f : A → A → ℝ) :
    mean (productLaw w) (fun x => f (x i) (x j)) = ∑ b, w j b * ∑ a, w i a * f a b := by
  rw [mean_update w i (hw i)]
  simp only [Function.update_self, Function.update_of_ne hij.symm]
  exact marginal w hw j (fun b => ∑ a, w i a * f a b)

/-- `lem:rows` Probability of a common parent. -/
theorem pair_mean (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (i j : I) (hij : i ≠ j) (hi : ∀ a, w i a = uniformCell A) :
    mean (productLaw w) (together i j) = uniformCell A := by
  unfold together
  rw [marginal_pair w hw i j hij (fun a b => if a = b then 1 else 0)]
  simp [mul_ite, hi, ← Finset.sum_mul, hw]

/-- `lem:rows` Probability of a triple collision. -/
theorem triple_mean (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ∀ a, w i a = uniformCell A) (hj : ∀ a, w j a = uniformCell A) :
    mean (productLaw w) (fun x => together i j x * together j k x) =
      (uniformCell A)^2 := by
  rw [mean_update w i (hw i)]
  have he (x : I → A) : ∑ a, w i a *
      (together i j (Function.update x i a) * together j k (Function.update x i a)) =
      uniformCell A * together j k x := by
    simp [together, Function.update_of_ne hij.symm, Function.update_of_ne hik.symm,
      hi, mul_ite]
  simp_rw [he]
  rw [sq, ← pair_mean w hw j k hjk hj]
  unfold mean
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => by ring)

private theorem centered_zero (w : I → A → ℝ) (i j : I)
    (hij : i ≠ j) (hi : ∀ a, w i a = uniformCell A) (hw : ∑ a, w i a = 1)
    (g : (I → A) → ℝ) (hg : ∀ x a, g (Function.update x i a) = g x) :
    mean (productLaw w) (fun x => pairContrast i j x * g x) = 0 := by
  rw [mean_update w i hw]
  have hz (x : I → A) : ∑ a, w i a * pairContrast i j (Function.update x i a) = 0 := by
    simp [pairContrast, together, Function.update_of_ne hij.symm, mul_sub, Finset.sum_sub_distrib,
      mul_ite, ← Finset.sum_mul, hw]
    rw [hi, sub_self]
  simp_rw [hg, ← mul_assoc, ← Finset.sum_mul, hz, zero_mul]
  simp [mean]

omit [Fintype I] [DecidableEq I] in
theorem contrast_symmetric (i j : I) (x : I → A) :
    pairContrast i j x = pairContrast j i x := by simp [pairContrast, together, eq_comm]

theorem pair_inner (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (i j k l : I) (hij : i ≠ j) (hi : ∀ a, w i a = uniformCell A)
    (hj : ∀ a, w j a = uniformCell A) :
    mean (productLaw w) (fun x => pairContrast i j x * pairContrast k l x) =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then uniformCell A * (1-uniformCell A) else 0 := by
  split
  · rename_i h
    have he (x : I → A) : pairContrast k l x = pairContrast i j x := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact contrast_symmetric ..
    have heq (x : I → A) : pairContrast i j x * pairContrast i j x =
        together i j x * (1 - 2*uniformCell A) + (uniformCell A)^2 := by
      unfold pairContrast together
      split <;> ring
    have hμ := pair_mean w hw i j hij hi
    unfold mean at *
    simp_rw [he, heq, mul_add, Finset.sum_add_distrib, ← mul_assoc,
      ← Finset.sum_mul, hμ, product_mass w hw]
    ring
  · rename_i h
    by_cases h' : i ≠ k ∧ i ≠ l
    · apply centered_zero w i j hij hi (hw i)
      intro x a
      simp [pairContrast, together, Function.update_of_ne h'.1.symm, Function.update_of_ne h'.2.symm]
    · have h'': j ≠ k ∧ j ≠ l := by grind
      simp_rw [contrast_symmetric i j]
      apply centered_zero w j i hij.symm hj (hw j)
      intro x a
      simp [pairContrast, together, Function.update_of_ne h''.1.symm, Function.update_of_ne h''.2.symm]

end SweepTracts
