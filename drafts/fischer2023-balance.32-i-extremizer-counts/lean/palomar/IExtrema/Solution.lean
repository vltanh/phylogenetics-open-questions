module
public import IExtrema.Main
public noncomputable section
namespace IExtremaChallenge
open IExtrema Filter Topology
open scoped BigOperators

theorem euler_counts (F : Family) : ∃ u, Euler F (count F) u := by
  apply IExtrema.euler_counts <;> assumption

theorem euler_unique (F : Family) (a u : ℕ → ℕ) (h : Euler F a u) :
    ∀ n, a n = count F n := by
  apply IExtrema.euler_unique <;> assumption

theorem total_minimizers (n : ℕ) (hn : 1 ≤ n) (corr : Bool) :
    (extremizers corr false false n).card = count .zero n := by
  apply IExtrema.total_minimizers <;> assumption

theorem mean_minimizers (n : ℕ) (hn : 4 ≤ n) (corr : Bool) :
    (extremizers corr true false n).card = count .zero n - count .empty n := by
  apply IExtrema.mean_minimizers <;> assumption

theorem mean_maximizers (n : ℕ) (hn : 4 ≤ n) :
    (extremizers false true true n).card = count .one n - count .empty n := by
  apply IExtrema.mean_maximizers <;> assumption

theorem corrected_maximizers (n : ℕ) (hn : n=5 ∨ 7≤n) :
    (extremizers true true true n).card = count .oddOne n - count .empty n := by
  apply IExtrema.corrected_maximizers <;> assumption

theorem exceptional_maximizers (n : ℕ) (hn : n=4 ∨ n=6) :
    (extremizers true true true n).card = 2 ∧
    ∀ t ∈ extremizers true true true n,
      statistic true true t = (if n=4 then 3/4 else 11/12) := by
  apply IExtrema.exceptional_maximizers <;> assumption

theorem tiny_sizes (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 3) (corr avg maximum : Bool) :
    (extremizers corr avg maximum n).card = (if n=3 then 2 else 1) := by
  apply IExtrema.tiny_sizes <;> assumption
end IExtremaChallenge
