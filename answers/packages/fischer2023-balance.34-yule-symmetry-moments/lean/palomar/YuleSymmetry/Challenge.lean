module

public import YuleSymmetry.Defs

public noncomputable section
namespace YuleSymmetryChallenge

open YuleSymmetry
open scoped BigOperators

theorem Shape.size_pos (t : Shape) : 0 < t.size := by
  sorry

theorem Shape.join_size (l r : Shape) : (l.join r).size = l.size + r.size := by
  sorry

theorem Shape.sym_lt_size (t : Shape) : t.sym < t.size := by
  sorry

theorem Shape.grow_length (t : Shape) : t.grow.length = t.size := by
  sorry

theorem Shape.grow_size {t u : Shape} (h : u ∈ t.grow) : u.size = t.size + 1 := by
  sorry

theorem histories_size {n : ℕ} {s : Shape} (h : s ∈ histories n) : s.size = n := by
  sorry

theorem total_histories (n : ℕ) (hn : 0 < n) : (histories n).length = (n-1).factorial := by
  sorry

theorem Shape.join_mem_shapes {l r : Shape}
    (hl : l ∈ shapes l.size) (hr : r ∈ shapes r.size) :
    l.join r ∈ shapes (l.size + r.size) := by
  sorry

theorem Shape.size_of_mem_shapes (j : ℕ) (t : Shape) (ht : t ∈ shapes j) : t.size = j := by
  sorry

theorem Shape.grow_mem_shapes {t u : Shape} (ht : t ∈ shapes t.size)
    (hu : u ∈ t.grow) : u ∈ shapes u.size := by
  sorry

theorem histories_mem_shapes {n : ℕ} {t : Shape} (h : t ∈ histories n) :
    t ∈ shapes n := by
  sorry

theorem sum_histories (n : ℕ) (f : Shape → ℝ) :
    ((histories n).map f).sum =
      ∑ t ∈ shapes n, (historyCount n t : ℝ) * f t := by
  sorry

theorem mass_eq_sum_histories (n k : ℕ) :
    (mass 1 n k : ℝ) = ((histories n).map (fun t => (t.sym : ℝ)^k)).sum := by
  sorry

theorem mass_one_zero (n : ℕ) (hn : 0 < n) : mass 1 n 0 = (n-1).factorial := by
  sorry

theorem moments_from_mass (n : ℕ) (hn : 0 < n) :
    muN n = (n:ℝ) - 1 - (mass 1 n 1 : ℝ)/(mass 1 n 0 : ℝ) ∧
    varN n = ((mass 1 n 2 : ℝ)*(mass 1 n 0 : ℝ) - (mass 1 n 1 : ℝ)^2) /
      (mass 1 n 0 : ℝ)^2 := by
  sorry

theorem weighted_visits_bound (j N : ℕ) : weightedVisits j N ≤ 2*(j+1)*N^2 := by
  sorry

theorem costs (N : ℕ) : weightedVisits 0 N ≤ 3*N^2 := by
  sorry

theorem mass_nonnegative (q n k : ℕ) : 0 ≤ mass q n k := by
  sorry

theorem mass_one_leaf (q k : ℕ) : mass q 1 k = (if k = 0 then 1 else 0) := by
  sorry

theorem exact_eval_of_recurrence
    (hrec : ∀ q n k, 0 < q → 2 ≤ n → mass q n k = step mass q n k)
    (fuel q n k : ℕ) (hq : 0 < q) (hn : 0 < n) (hf : n ≤ fuel) :
    eval fuel q n k = mass q n k := by
  sorry

theorem finite_moments_of_recurrence
    (hrec : ∀ q n k, 0 < q → 2 ≤ n → mass q n k = step mass q n k)
    (n : ℕ) (hn : 0 < n) :
    row n 0 = (n-1).factorial ∧
    muN n = (n : ℝ) - 1 - row n 1 / row n 0 ∧
    varN n = (row n 2 * row n 0 - (row n 1)^2) / (row n 0)^2 := by
  sorry

theorem Shape.code_eq_iff_unorderedIso (t u : Shape) :
    t.code = u.code ↔ t.unorderedIso u := by
  sorry

theorem Shape.size_of_unorderedIso {t u : Shape} (h : t.unorderedIso u) : t.size = u.size := by
  sorry

theorem Shape.join_sym_of_size_ne (l r : Shape) (h : l.size ≠ r.size) :
    (l.join r).sym = l.sym + r.sym := by
  sorry

theorem Shape.protected_join_difference (l l' r : Shape)
    (hsize : l.size = l'.size) (h : l.size ≠ r.size) :
    ((l'.join r).sym : ℤ) - ((l.join r).sym : ℤ) = (l'.sym : ℤ) - (l.sym : ℤ) := by
  sorry

theorem equal_child_binomial (s : ℤ) (k : ℕ) :
    (2*s+1)^k = ∑ l ∈ Finset.range (k+1), (k.choose l : ℤ) * 2^l * s^l := by
  sorry

theorem entry_bound_by_shape_count (q n k d : ℕ) (hn : 0 < n) (hk : k ≤ d) :
    0 ≤ mass q n k ∧
      mass q n k ≤ ((shapes n).card : ℤ) * ((n-1).factorial : ℤ)^q * (n : ℤ)^d := by
  sorry

end YuleSymmetryChallenge
