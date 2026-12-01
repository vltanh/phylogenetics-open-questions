import ConditionalKR.Main

namespace ConditionalKRChallenge

open ConditionalKR
open scoped BigOperators

-- Theorem 1
theorem no_reference_only_scale
    (s : ℝ → ℝ)
    (positive : ∀ a : ℝ, 0 < a → 0 < s a)
    (extension : ∀ a b : ℝ, 0 < a → a ≤ b → s a = s b)
    (homogeneous : ∀ a c : ℝ, 0 < a → 0 < c → s (c * a) = c * s a) : False := by
  exact ConditionalKR.no_reference_only_scale s positive extension homogeneous

-- Theorem 2
theorem dp_correct (t : PoolTree) (k : ℕ) : dp t k = maximum t k := by
  exact ConditionalKR.dp_correct t k

-- Theorem 3(a)
theorem normalized_bounds (t : PoolTree) (n : ℕ) (a : Choice t)
    (ha : selected t a = n) : 0 ≤ normalized t n a ∧ normalized t n a ≤ 1 := by
  exact ConditionalKR.normalized_bounds t n a ha

-- Theorem 3(b)
theorem normalized_attained (t : PoolTree) (n : ℕ) (hn : n ≤ mass t)
    (hm : maximum t n ≠ 0) :
    ∃ a : Choice t, selected t a = n ∧ normalized t n a = 1 := by
  exact ConditionalKR.normalized_attained t n hn hm

-- Theorem 3(c)
theorem unique_sharp_denominator (t : PoolTree) (n : ℕ) (hn : n ≤ mass t)
    (d : ℚ) (hd : 0 < d)
    (upper : ∀ a : Choice t, selected t a = n → (score t a : ℚ) / d ≤ 1)
    (sharp : ∃ a : Choice t, selected t a = n ∧ (score t a : ℚ) / d = 1) :
    d = (maximum t n : ℚ) := by
  exact ConditionalKR.unique_sharp_denominator t n hn d hd upper sharp

-- Lemma 4(1), score
theorem subdivision_score (l₁ l₂ : ℕ) (t : PoolTree) (a : Choice t) :
    score (.edge (l₁ + l₂) t) a = score (.edge l₁ (.edge l₂ t)) a := by
  exact ConditionalKR.subdivision_score l₁ l₂ t a

-- Lemma 4(2), score
theorem empty_branch_score (l : ℕ) (t : PoolTree) (a : Choice t) :
    score (.fork t (.edge l (.leaf 0))) (a, (0 : Fin 1)) = score t a := by
  exact ConditionalKR.empty_branch_score l t a

-- Lemma 4(3)
theorem reverse_split (n c x : ℕ) (hc : c ≤ 2 * n) (hx : x ≤ c)
    (hxn : x ≤ n) (hother : n - x ≤ 2 * n - c) :
    Nat.dist (2 * (n - x)) (2 * n - c) = Nat.dist (2 * x) c := by
  exact ConditionalKR.reverse_split n c x hc hx hxn hother

-- Lemma 4(4)
theorem common_scale_ratio (a b q : ℚ) (hq : q ≠ 0) :
    (q * a) / (q * b) = a / b := by
  exact ConditionalKR.common_scale_ratio a b q hq

-- Lemma 4(1), maximum and ratio
theorem subdivision_invariant (l₁ l₂ : ℕ) (t : PoolTree) (k : ℕ) (a : Choice t) :
    maximum (.edge (l₁ + l₂) t) k = maximum (.edge l₁ (.edge l₂ t)) k ∧
    normalized (.edge (l₁ + l₂) t) k a = normalized (.edge l₁ (.edge l₂ t)) k a := by
  exact ConditionalKR.subdivision_invariant l₁ l₂ t k a

-- Lemma 4(2), maximum and ratio
theorem empty_extension_invariant (l : ℕ) (t : PoolTree) (k : ℕ) (a : Choice t) :
    maximum (.fork t (.edge l (.leaf 0))) k = maximum t k ∧
    normalized (.fork t (.edge l (.leaf 0))) k (a, (0 : Fin 1)) = normalized t k a := by
  exact ConditionalKR.empty_extension_invariant l t k a

-- Theorem 5(a)
theorem star_upper_and_equality {ι : Type*} [Fintype ι]
    (c a : ι → ℕ) (ha : ∀ i, a i ≤ c i) :
    starScore c a ≤ ∑ i, c i ∧
      (starScore c a = ∑ i, c i ↔ ∀ i, a i = 0 ∨ a i = c i) := by
  exact ConditionalKR.star_upper_and_equality c a ha

-- Theorem 5(b)
theorem star_partition_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℕ) (n : ℕ) :
    (∃ a : ι → ℕ, StarFeasible c n a ∧ starScore c a = ∑ i, c i) ↔
      BalancedPartition c n := by
  exact ConditionalKR.star_partition_iff c n

-- Theorem 6(a)
theorem cutResidual_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c a : ι → ℕ) (cuts : κ → Finset ι) (lengths : κ → ℕ)
    (ha : ∀ i, a i ≤ c i) : cutResidual c a cuts lengths ≤ cutBound c lengths := by
  exact ConditionalKR.cutResidual_le c a cuts lengths ha

-- Theorem 6(b)
theorem amplified_partition_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (c : ι → ℕ) (n : ℕ) (cuts : κ → Finset ι) (lengths : κ → ℕ) :
    (∃ a : ι → ℕ, StarFeasible c n a ∧
      (cutBound c lengths + 1) * (∑ i, c i) ≤
        (cutBound c lengths + 1) * starScore c a + cutResidual c a cuts lengths) ↔
      BalancedPartition c n := by
  exact ConditionalKR.amplified_partition_iff c n cuts lengths

end ConditionalKRChallenge
