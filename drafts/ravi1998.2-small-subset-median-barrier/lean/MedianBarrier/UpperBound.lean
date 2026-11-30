import MedianBarrier.Candidates

namespace MedianBarrier

open Finset
open scoped BigOperators

lemma double_incidence {n : ℕ} (v : Fin n → ℕ) :
    (∑ j, ∑ i, if j = i then 0 else v j + v i) = 2 * (n - 1) * ∑ i, v i := by
  have hrow (j : Fin n) : (∑ i, if j = i then 0 else v j) = (n - 1) * v j := by
    simpa [Nat.mul_comm] using sum_zero_at (univ : Finset (Fin n)) j (v j)
  have hside : (∑ j, ∑ i, if j = i then 0 else v j) = (n - 1) * ∑ j, v j := by
    simp_rw [hrow]
    rw [mul_sum]
  have hother : (∑ j, ∑ i, if j = i then 0 else v i) = (n - 1) * ∑ i, v i := by
    rw [sum_comm]
    have hswap (i j : Fin n) : (if j = i then 0 else v i) =
        if i = j then 0 else v i := by simp [eq_comm]
    simp_rw [hswap]
    exact hside
  have hsplit (i j : Fin n) : (if j = i then 0 else v j + v i) =
      (if j = i then 0 else v j) + (if j = i then 0 else v i) := by
    split_ifs <;> rfl
  simp_rw [hsplit, sum_add_distrib]
  rw [hside, hother]
  ring

/- The classical leaf-medoid averaging upper bound, including its exact
   finite-n improvement. No finiteness assumption is made on the ambient metric. -/
theorem star_medoid_upper {α : Type*} {n : ℕ} (d : α → α → ℕ)
    (hd : IsMetricScoring d) (leaves : Fin n → α) (center : α) (hn : 0 < n) :
    ∃ j : Fin n, n * metricStarCost d leaves (leaves j) ≤
      2 * (n - 1) * metricStarCost d leaves center := by
  have hpoint (j i : Fin n) : d (leaves j) (leaves i) ≤
      if j = i then 0 else d center (leaves j) + d center (leaves i) := by
    by_cases h : j = i
    · subst i; simp [hd.1]
    · rw [if_neg h]
      have ht := hd.2.2.2 (leaves j) center (leaves i)
      simpa only [hd.2.1 (leaves j) center] using ht
  have hsum : (∑ j, metricStarCost d leaves (leaves j)) ≤
      2 * (n - 1) * metricStarCost d leaves center := by
    calc
      (∑ j, metricStarCost d leaves (leaves j)) ≤
          ∑ j, ∑ i, if j = i then 0 else d center (leaves j) + d center (leaves i) := by
        apply sum_le_sum
        intro j _
        exact sum_le_sum (fun i _ => hpoint j i)
      _ = 2 * (n - 1) * metricStarCost d leaves center :=
        double_incidence (fun i => d center (leaves i))
  by_contra hnot
  push_neg at hnot
  let j₀ : Fin n := ⟨0, hn⟩
  have hs := sum_lt_sum
    (s := (univ : Finset (Fin n)))
    (f := fun _ => 2 * (n - 1) * metricStarCost d leaves center)
    (g := fun j => n * metricStarCost d leaves (leaves j))
    (fun j _ => Nat.le_of_lt (hnot j))
    ⟨j₀, mem_univ _, hnot j₀⟩
  have hs' : n * (2 * (n - 1) * metricStarCost d leaves center) <
      n * (∑ j, metricStarCost d leaves (leaves j)) := by
    simpa [← mul_sum] using hs
  have hu := Nat.mul_le_mul_left n hsum
  omega

end MedianBarrier
