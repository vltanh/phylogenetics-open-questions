import TripletDistance.Sparse

namespace TripletDistance
open scoped BigOperators
variable {L : Type*} [DecidableEq L]

/-- `pair2` counts ordered pairs of distinct labels with product weights. -/
theorem pair2_ordered (w : L → ℚ) (s : Finset L) :
    pair2 w s = ∑ a ∈ s, ∑ b ∈ s, if a ≠ b then w a * w b else 0 := by
  have pointwise (a b : L) :
      w a * w b = (if a = b then w a ^ 2 else 0) +
        (if a ≠ b then w a * w b else 0) := by
    by_cases h : a = b
    · subst b; simp [pow_two]
    · simp [h]
  have square : mass w s ^ 2 =
      mass (fun a => w a ^ 2) s +
      ∑ a ∈ s, ∑ b ∈ s, if a ≠ b then w a * w b else 0 := by
    calc
      _ = ∑ a ∈ s, ∑ b ∈ s,
          ((if a = b then w a ^ 2 else 0) +
            (if a ≠ b then w a * w b else 0)) := by
        rw [pow_two, mass, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        exact pointwise a b
      _ = _ := by simp [Finset.sum_add_distrib, mass, eq_comm]
  unfold pair2
  rw [square]
  ring

/-- The mixed-count formula extends from cardinalities by product weighting. -/
theorem weighted_singleton_elision (w : L → ℚ) (X Y : Finset L)
    (h : Disjoint X Y) (a : L) :
    mass w Y * pair2 w (X ∩ {a}) +
      2 * mass w (X ∩ {a}) * mass w (Y ∩ {a}) *
        (mass w X - mass w (X ∩ {a})) = 0 := by
  rw [pair2_inter_singleton]
  have hz := singleton_cross_zero w X Y h a
  calc
    _ = 2 * (mass w (X ∩ {a}) * mass w (Y ∩ {a})) *
        (mass w X - mass w (X ∩ {a})) := by ring
    _ = 0 := by rw [hz]; ring

end TripletDistance
