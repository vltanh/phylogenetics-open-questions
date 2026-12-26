module

public import IExtrema.Main

public noncomputable section
namespace IExtremaChallenge
open IExtrema
open scoped BigOperators

theorem total_minimizers (n : ℕ) (hn : 1 ≤ n) (corr : Bool) :
    (extremizers corr false false n).card = count .zero n := by
  exact IExtrema.total_minimizers n hn corr

theorem mean_minimizers (n : ℕ) (hn : 4 ≤ n) (corr : Bool) :
    (extremizers corr true false n).card = count .zero n - count .empty n := by
  exact IExtrema.mean_minimizers n hn corr

theorem mean_maximizers (n : ℕ) (hn : 4 ≤ n) :
    (extremizers false true true n).card = count .one n - count .empty n := by
  exact IExtrema.mean_maximizers n hn

theorem corrected_maximizers (n : ℕ) (hn : n=5 ∨ 7≤n) :
    (extremizers true true true n).card = count .oddOne n - count .empty n := by
  exact IExtrema.corrected_maximizers n hn

theorem exceptional_maximizers (n : ℕ) (hn : n=4 ∨ n=6) :
    (extremizers true true true n).card = 2 ∧
    ∀ t ∈ extremizers true true true n,
      statistic true true t = (if n=4 then 3/4 else 11/12) := by
  exact IExtrema.exceptional_maximizers n hn

theorem tiny_sizes (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 3) (corr avg maximum : Bool) :
    (extremizers corr avg maximum n).card = (if n=3 then 2 else 1) := by
  exact IExtrema.tiny_sizes n hn corr avg maximum

theorem euler_solutions_unique {F : Family} {a b u v : ℕ → ℕ}
    (ha : Euler F a u) (hb : Euler F b v) :
    ∀ n, a n = b n ∧ u n = v n := by
  exact IExtrema.euler_solutions_unique ha hb

theorem euler_unique_of_count_solution (F : Family) (hex : ∃ v, Euler F (count F) v)
    (a u : ℕ → ℕ) (h : Euler F a u) : ∀ n, a n = count F n := by
  exact IExtrema.euler_unique_of_count_solution F hex a u h

theorem forest_remainder_of_convolution {a u : ℕ → ℕ} {n : ℕ}
    (hn : 0 < n) (hzero : u 0 = 1)
    (hconv : n * u n = ∑ k ∈ Finset.Icc 1 n, divisors a k * u (n - k)) :
    forestRemainder a u n = u n - a n := by
  exact IExtrema.forest_remainder_of_convolution hn hzero hconv

theorem euler_of_forest_identity {F : Family} {a u : ℕ → ℕ}
    (ha0 : a 0 = 0) (hu0 : u 0 = 1) (hsub : ∀ n, a n ≤ u n)
    (hconv : ∀ n, 1 ≤ n → n * u n = ∑ k ∈ Finset.Icc 1 n, divisors a k * u (n - k))
    (hc : ∀ n, 1 ≤ n → a n =
      (if n = 1 then 1 else 0) + (u n - a n) - rejected F a n) :
    Euler F a u := by
  exact IExtrema.euler_of_forest_identity ha0 hu0 hsub hconv hc

theorem sortCodes_eq_mergeSort (xs : List (List ℕ)) :
    sortCodes xs = xs.mergeSort (· ≤ ·) := by
  exact IExtrema.sortCodes_eq_mergeSort xs

end IExtremaChallenge
