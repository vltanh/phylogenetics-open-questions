module

public import CollessWeights.Defs

public noncomputable section
namespace CollessWeightsChallenge
open CollessWeights
open Polynomial
open scoped BigOperators

theorem profile_nil (k : ℕ) : profile k [] = 0 := by
  sorry

theorem profile_cons (k d : ℕ) (w : List ℕ) :
    profile k (d::w) = (if k = d then 1 else 0) + d * profile k w := by
  sorry

theorem profile_zero_of_not_mem (k : ℕ) (w : List ℕ) (hk : k ∉ w) :
    profile k w = 0 := by
  sorry

theorem profile_append (k : ℕ) (u v : List ℕ) :
    profile k (u++v) = profile k u + u.prod * profile k v := by
  sorry

theorem profile_lt_product (w : List ℕ) (hw : allowed w) (k : ℕ) :
    profile k w < w.prod := by
  sorry

theorem last_degree_dominates (w : List ℕ) (d k : ℕ) (hw : allowed w) (hk : k ≠ d) :
    profile k (w++[d]) < profile d (w++[d]) := by
  sorry

theorem degree_conservation (w : List ℕ) :
    (∑ k ∈ w.toFinset, (profile k w : ℝ) * ((k:ℝ)-1)) = (w.prod:ℝ)-1 := by
  sorry

theorem adjusted_size (f : ℕ → ℝ) (w : List ℕ) (hw : allowed w) :
    fsize f (regular w) = profileSize f w := by
  sorry

theorem prod_eq_of_profiles (u v : List ℕ) (hu : allowed u) (hv : allowed v)
    (h : ∀ k, 2 ≤ k → profile k u = profile k v) : u.prod = v.prod := by
  sorry

theorem recover_profile (u v : List ℕ) (hu : allowed u) (hv : allowed v)
    (eqP : ∀ k, 2 ≤ k → profile k u = profile k v) : u = v := by
  sorry

theorem regular_valid {w : List ℕ} (hw : allowed w) : Valid (regular w) := by
  sorry

theorem regular_symmetric (w : List ℕ) : FullySymmetric (regular w) := by
  sorry

theorem regular_iso_injective {u v : List ℕ} (hu : allowed u) (hv : allowed v)
    (he : Iso (regular u) (regular v)) : u = v := by
  sorry

theorem regular_leaves {w : List ℕ} (hw : allowed w) : leaves (regular w) = w.prod := by
  sorry

theorem iso_fsize (f : ℕ → ℝ) {T U : CollessWeights.Tree} (h : Iso T U) :
    fsize f T = fsize f U := by
  sorry

theorem symmetric_word (T : CollessWeights.Tree) (hT : Valid T) (hS : FullySymmetric T) :
    ∃ w, allowed w ∧ Iso T (regular w) := by
  sorry

theorem index_nonneg (D : Dissimilarity) (hD : Faithful D) (f : ℕ → ℝ) (T : CollessWeights.Tree) :
    0 ≤ index D f T := by
  sorry

theorem symmetric_index_zero (D : Dissimilarity) (hD : Faithful D)
    (f : ℕ → ℝ) (T : CollessWeights.Tree) (h : FullySymmetric T) : index D f T = 0 := by
  sorry

theorem hyperplane_criterion (D : Dissimilarity) (hD : Faithful D) (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) : Sound D f ↔ ∀ u v, allowed u → allowed v →
      u ≠ v → profileSize f u ≠ profileSize f v := by
  sorry

theorem primeAt_prime (d : ℕ) : Nat.Prime (primeAt d) := by
  sorry

theorem primeAt_le_power (d : ℕ) (hd : 1 ≤ d) : primeAt d ≤ 2^d := by
  sorry

theorem prime_weight_nonneg (d : ℕ) : 0 ≤ primeWeight d := by
  sorry

theorem prime_growth : CombGrowth primeWeight := by
  sorry

theorem code_is_size (T : CollessWeights.Tree) (hT : Valid T) :
    Real.exp (fsize primeWeight T) = (code T : ℝ) := by
  sorry

theorem code_bound (T : CollessWeights.Tree) (hT : Valid T) :
    1 ≤ code T ∧ code T ≤ 2^(2*(leaves T - 1)) := by
  sorry

theorem prime_gap (n : ℕ) (T U : CollessWeights.Tree) (hT : Valid T) (hU : Valid U)
    (bt : leaves T ≤ n) (bu : leaves U ≤ n)
    (different : fsize primeWeight T ≠ fsize primeWeight U) :
    (1:ℝ)/2^(2*(n-1)) ≤ |fsize primeWeight T - fsize primeWeight U| := by
  sorry

theorem tower_power (p m d : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    (tower p m d)^(m^d) = (p : ℝ) := by
  sorry

theorem tower_bounds (p m d : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    1 < tower p m d ∧ tower p m d ≤ (p : ℝ) := by
  sorry

theorem tower_growth (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    CombGrowth (tower p m) := by
  sorry

theorem prime_binomial_irreducible (p n : ℕ) (hp : Nat.Prime p) (hn : 0 < n) :
    Irreducible ((X : ℚ[X])^n - C (p:ℚ)) := by
  sorry

theorem tower_rebase (p m M d : ℕ) (hm : 2 ≤ m) (hd : d ≤ M) :
    (tower p m M)^(m^(M-d)) = tower p m d := by
  sorry

theorem profile_size_with_leaves (f : ℕ → ℝ) (w : List ℕ) (hw : allowed w) :
    fsize f (regular w) = (w.prod:ℝ)*f 0 +
      ∑ d ∈ w.toFinset, (profile d w : ℝ) * f d := by
  sorry

theorem tower_sound (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m)
    (D : Dissimilarity) (hD : Faithful D) : Sound D (tower p m) := by
  sorry

theorem regular_code_valuation (w : List ℕ) (hw : allowed w) (k : ℕ) (hk : 2 ≤ k) :
    (code (regular w)).factorization (primeAt k) = profile k w := by
  sorry

theorem prime_sound (D : Dissimilarity) (hD : Faithful D) : Sound D primeWeight := by
  sorry

theorem prime_comb_from_growth (D : Dissimilarity)
    (comb_max : ∀ f, (∀ k, 0 ≤ f k) → CombGrowth f → UniqueCombMax D f) :
    UniqueCombMax D primeWeight := by
  sorry

theorem tower_comb_from_growth (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m)
    (D : Dissimilarity)
    (comb_max : ∀ f, (∀ k, 0 ≤ f k) → CombGrowth f → UniqueCombMax D f) :
    UniqueCombMax D (tower p m) := by
  sorry

theorem colliding_words_unsound (D : Dissimilarity) (hD : Faithful D)
    (f : ℕ → ℝ) (hpos : ∀ k, 0 ≤ f k) (u v : List ℕ) (hu : allowed u) (hv : allowed v)
    (hne : u ≠ v) (he : fsize f (regular u) = fsize f (regular v)) : ¬ Sound D f := by
  sorry

end CollessWeightsChallenge
