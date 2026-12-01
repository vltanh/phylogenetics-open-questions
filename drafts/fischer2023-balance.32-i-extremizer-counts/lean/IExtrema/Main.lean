module
public import IExtrema.Defs
public noncomputable section
namespace IExtrema

theorem euler_counts (F : Family) : ∃ u, Euler F (count F) u := by
  sorry

theorem euler_unique (F : Family) (a u : ℕ → ℕ) (h : Euler F a u) :
    ∀ n, a n = count F n := by
  sorry

theorem total_minimizers (n : ℕ) (hn : 1 ≤ n) (corr : Bool) :
    (extremizers corr false false n).card = count .zero n := by
  sorry

theorem mean_minimizers (n : ℕ) (hn : 4 ≤ n) (corr : Bool) :
    (extremizers corr true false n).card = count .zero n - count .empty n := by
  sorry

theorem mean_maximizers (n : ℕ) (hn : 4 ≤ n) :
    (extremizers false true true n).card = count .one n - count .empty n := by
  sorry

theorem corrected_maximizers (n : ℕ) (hn : n=5 ∨ 7≤n) :
    (extremizers true true true n).card = count .oddOne n - count .empty n := by
  sorry

theorem exceptional_maximizers (n : ℕ) (hn : n=4 ∨ n=6) :
    (extremizers true true true n).card = 2 ∧
    ∀ t ∈ extremizers true true true n,
      statistic true true t = (if n=4 then 3/4 else 11/12) := by
  sorry

theorem tiny_sizes (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 3) (corr avg maximum : Bool) :
    (extremizers corr avg maximum n).card = (if n=3 then 2 else 1) := by
  sorry

end IExtrema
