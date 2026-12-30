module

public import TreeSwap.Nearest

@[expose] public section

namespace TreeSwap
open Finset

theorem min_hinge (a t : ℝ) : min a t = a - hinge a t := by
  by_cases h : a ≤ t
  · rw [min_eq_left h, hinge, max_eq_left (sub_nonpos.mpr h)]
    ring
  · have hta : t ≤ a := le_of_not_ge h
    rw [min_eq_right hta, hinge, max_eq_right (sub_nonneg.mpr hta)]
    ring

theorem swap_delta_formula {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (U S : Finset V) (w : V → ℝ) (a b : V → V)
    (pairs : ∀ x ∈ U, NearestPair d S x (a x) (b x)) (m f : V) :
    cost d U w (exchange S m f) - cost d U w S =
      formulaScore d U w (fun x => d x (a x)) (fun x => d x (b x)) a m f := by
  classical
  unfold cost formulaScore coneSum removal
  simp only [← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  rw [nearest_after_swap (pairs x hx), nearest_pair_cost (pairs x hx)]
  by_cases h : a x = m
  · simp only [ownedWeight, if_pos h]
    rw [min_hinge]
    ring
  · simp only [ownedWeight, if_neg h, zero_mul, sub_zero, add_zero]
    rw [min_hinge]
    ring

/-- A scalar suffix table needs just total weight and weighted threshold. -/
theorem threshold_moments {I : Type*} [DecidableEq I]
    (A : Finset I) (w t : I → ℝ) (q : ℝ) :
    (∑ i ∈ A, w i * hinge (t i) q) =
      (∑ i ∈ A.filter (fun i => q < t i), w i * t i) -
        q * (∑ i ∈ A.filter (fun i => q < t i), w i) := by
  classical
  rw [mul_sum, ← sum_sub_distrib]
  simp only [sum_filter]
  apply sum_congr rfl
  intro i hi
  by_cases h : q < t i
  · simp only [h, if_pos, hinge, max_eq_right (sub_nonneg.mpr h.le)]
    ring
  · have ht : t i ≤ q := le_of_not_gt h
    simp [h, hinge, max_eq_left (sub_nonpos.mpr ht)]

theorem incidence_budget {V C : Type*} [DecidableEq V]
    (U : Finset V) (ancestors : V → Finset C) (h : ℕ)
    (bounded : ∀ x ∈ U, (ancestors x).card ≤ h) :
    incidenceCount U ancestors ≤ U.card * h := by
  unfold incidenceCount
  calc
    (∑ x ∈ U, (ancestors x).card) ≤ ∑ _x ∈ U, h := sum_le_sum bounded
    _ = U.card * h := by simp

end TreeSwap
