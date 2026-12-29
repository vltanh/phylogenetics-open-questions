module

public import MultitypeSackin.Defs

public section

namespace MultitypeSackin

theorem perron_lower_bound (d : ℕ) (m : Model d) (P : Perron m)
    (connected : irreducible m) :
    2 ≤ coefficient P ∧ (coefficient P = 2 ↔ ∀ i j, m.rate i = m.rate j) := by
  sorry

theorem split_depth_total {d : ℕ} (p : Population d) (i : Fin p.length)
    (j k z : Fin d) :
    depthSum (split p i j k) z + (if (p.get i).1 = z then (p.get i).2 else 0) =
      depthSum p z + (if j = z then (p.get i).2 + 1 else 0) +
        (if k = z then (p.get i).2 + 1 else 0) := by
  sorry

theorem reset_normalized_step (a : ℝ) (valid : -2 < a) (n : ℕ) :
    (resetMeans a (n + 3)).1 / ((n : ℝ) + 3) -
        (resetMeans a (n + 2)).1 / ((n : ℝ) + 2) =
      2 / ((n : ℝ) + 3) + correctionSummand a (n + 2) := by
  sorry

theorem reset_finite_sum (a : ℝ) (valid : -2 < a) (n : ℕ) :
    (resetMeans a (n + 2)).1 / ((n : ℝ) + 2) =
      1 + ∑ k ∈ Finset.range n, (2 / ((k : ℝ) + 3) + correctionSummand a (k + 2)) := by
  sorry

end MultitypeSackin
