module
public import SymMoments.Defs
public noncomputable section
namespace SymMoments
open scoped BigOperators

theorem shape_labellings (s : Shape) :
    (decorations s).card * 2 ^ s.sym = s.size.factorial := by
  sorry

theorem singleton (q k : ℕ) : mass q 1 k = (if k = 0 then 1 else 0) := by
  sorry

theorem moment_recurrence (q n k : ℕ) (hn : 2 ≤ n) :
    2 * mass q n k = doubledStep mass q n k := by
  sorry

theorem eval_correct (fuel q n k : ℕ) (hn : 0 < n) (hfuel : n ≤ fuel) :
    eval fuel q n k = mass q n k := by
  sorry

theorem uniform_raw (n k : ℕ) (hn : 0 < n) :
    average n (fun t => (t.erase.sym : ℝ)^k) = row n k / row n 0 := by
  sorry

theorem index_moments (n : ℕ) (hn : 0 < n) :
    indexMean n = (n : ℝ) - 1 - row n 1 / row n 0 ∧
    indexVar n = (row n 2 * row n 0 - (row n 1)^2) / (row n 0)^2 := by
  sorry

theorem all_index_moments (n k : ℕ) (hn : 0 < n) :
    average n (fun t => (sni t : ℝ)^k) =
      ∑ l ∈ Finset.range (k+1), (k.choose l : ℝ) * ((n : ℝ)-1)^(k-l) *
        (-1 : ℝ)^l * row n l / row n 0 := by
  sorry

theorem table_sizes (N : ℕ) : sizeCells N ≤ 2*N ∧ splitVisits N ≤ 2*N^2 := by
  sorry

theorem entry_bound (q n k d : ℕ) (hn : 1 ≤ n) (hk : k ≤ d) :
    0 ≤ mass q n k ∧ mass q n k ≤ (n : ℤ)^d * 2^(q*(n-1)) * 4^(n-1) := by
  sorry

theorem catalan_mass (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) * eval n 1 n 0 = (Nat.choose (2*n-2) (n-1) : ℤ) := by
  sorry

end SymMoments
