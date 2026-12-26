module

public import PamPosteriorTrees.Defs

public section

open scoped BigOperators
open scoped Classical

namespace PamPosteriorTrees

/-- On each product fibre, the mass of the blockwise product factors into the block masses. -/
theorem product_fibre_mass {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (W : I → A → ℝ) (ok : I → A → Prop) [∀ i a, Decidable (ok i a)] :
    (∑ x : I → A, if ∀ i, ok i (x i) then ∏ i, W i (x i) else 0) =
      ∏ i, ∑ a, if ok i a then W i a else 0 := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ∀ i, ok i (x i)
  · simp [hx]
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    have hz := Finset.prod_eq_zero (f := fun j => if ok j (x j) then W j (x j) else 0)
      (Finset.mem_univ i)
      (show (if ok i (x i) then W i (x i) else 0) = 0 by simp [hi])
    rw [hz]
    exact ite_eq_right (fun hall => hi (hall i))

/-- A fixed coordinate in a product of normalized laws has its input mass. -/
theorem normalized_product_marginal {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (W : I → A → ℝ) (hW : ∀ i, ∑ a, W i a = 1) (i : I) (a : A) :
    (∑ x : I → A, if x i = a then ∏ j, W j (x j) else 0) = W i a := by
  classical
  let ok (j : I) (v : A) := j = i → v = a
  have hiff (x : I → A) : (∀ j, ok j (x j)) ↔ x i = a :=
    ⟨fun h => h i rfl, fun h j hj => by simpa [ok, hj] using h⟩
  calc
    _ = ∑ x : I → A, if ∀ j, ok j (x j) then ∏ j, W j (x j) else 0 := by
      apply Finset.sum_congr (Finset.ext fun _ => by simp)
      intro x _
      simp [hiff x]
    _ = ∏ j, ∑ v, if ok j v then W j v else 0 := product_fibre_mass W ok
    _ = W i a := ?_

  have hrepl (j : I) : (∑ v, if ok j v then W j v else 0) = if j = i then W i a else 1 := by
    by_cases hj : j = i
    · subst j
      simp [ok]
    · simp [ok, hj, hW]
  simp_rw [hrepl]
  simp

/-- Conditional block masses sum to one when the chosen total has positive mass. -/
theorem normalized_block_mass {K : Type*} [Fintype K] (val : K → ℝ)
    (X : K → K → ℝ) (t : ℝ) (h : 0 < blockMass val X t) :
    (∑ pair : K × K,
      if val pair.1 + val pair.2 = t then X pair.1 pair.2 / blockMass val X t else 0) = 1 := by
  classical
  rw [← Finset.sum_filter]
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt h)

end PamPosteriorTrees
