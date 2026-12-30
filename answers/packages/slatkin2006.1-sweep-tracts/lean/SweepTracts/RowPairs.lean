module

public import SweepTracts.Cylinder

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

omit [Fintype I] [DecidableEq I] in
theorem retained_total (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (d : ℝ) (x : I → A) (i : I) : ∑ a, retained w d x i a = 1 := by
  simp [retained, Finset.sum_add_distrib, ← Finset.mul_sum, hw]

theorem pair_retention (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (d : ℝ) (x : I → A) (i j : I) (hij : i ≠ j)
    (hi : ∀ a, w i a = uniformCell A) (hj : ∀ a, w j a = uniformCell A) :
    future w (pairContrast i j) d x = Real.exp (-d)^2 * pairContrast i j x := by
  let v := retained w d x
  let t := Real.exp (-d)
  have hh (a : A) : v i a = (if x i = a then t else 0) + (1-t)*uniformCell A := by
    simp [v, retained, t, hi]
  have hm : mean (productLaw v) (together i j) = t * v j (x i) + (1-t)*uniformCell A := by
    have hv (b : A) : ∑ a, v i a * (if a = b then (1:ℝ) else 0) = v i b := by
      simp [mul_ite]
    rw [show together i j = (fun z : I → A => if z i = z j then (1:ℝ) else 0) from rfl,
        marginal_pair v (retained_total w hw d x) i j hij (fun a b => if a = b then 1 else 0)]
    simp_rw [hv, hh, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [show ∑ a, v j a = 1 from retained_total w hw d x j]
    simp [mul_ite, mul_comm t]
  change mean (productLaw v) (fun y => together i j y - uniformCell A) = _
  unfold mean at *
  simp_rw [mul_sub, Finset.sum_sub_distrib, hm, ← Finset.sum_mul,
    product_mass v (retained_total w hw d x)]
  simp only [v, retained, hj, t, pairContrast, together]
  by_cases he : x i = x j
  · simp only [he, ↓reduceIte]
    ring
  · simp only [ite_eq_right he, ite_eq_right (Ne.symm he)]
    ring

/-- `lem:rows` Covariance of equality contrasts across markers. -/
theorem linked_pairs (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (d : ℝ) (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
    (hi : ∀ a, w i a = uniformCell A) (hj : ∀ a, w j a = uniformCell A)
    (hk : ∀ a, w k a = uniformCell A) (hl : ∀ a, w l a = uniformCell A) :
    jointMean w d (fun x y => pairContrast i j x * pairContrast k l y) =
      Real.exp (-d)^2 * (if (i = k ∧ j = l) ∨ (i = l ∧ j = k)
        then uniformCell A * (1-uniformCell A) else 0) := by
  have he (x) : future w (fun y => pairContrast i j x * pairContrast k l y) d x =
      pairContrast i j x * future w (pairContrast k l) d x := by
    unfold future
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  unfold jointMean
  simp_rw [he, pair_retention w hw d _ k l hkl hk hl]
  rw [← pair_inner w hw i j k l hij hi hj]
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

omit [Fintype I] [DecidableEq I] in
/-- `lem:changes` Triple increment split into pair contrasts and a tie mark. -/
theorem triplet_split (x : I → A) (i j k : I) (tie : Bool) :
    tripletChange (x i) (x j) (x k) tie =
      (pairContrast i k x + pairContrast j k x - 2 * pairContrast i j x) / 3 +
      together i j x * together j k x * ((if tie then 1 else 0) - 2/3) := by
  unfold tripletChange pairContrast together
  by_cases he : x i = x j
  · simp only [he, ↓reduceIte]
    split <;> ring
  · simp only [ite_eq_right he]
    by_cases h₁ : x i = x k
    · have h₂ : x j ≠ x k := by exact fun h => he (h₁.trans h.symm)
      simp [h₁, h₂]
      ring
    · by_cases h₂ : x j = x k <;> simp only [h₁, h₂, false_or, ↓reduceIte]
      all_goals ring

end SweepTracts
