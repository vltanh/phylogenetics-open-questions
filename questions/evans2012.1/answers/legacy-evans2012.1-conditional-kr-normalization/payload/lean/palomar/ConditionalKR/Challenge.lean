import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace ConditionalKR

open scoped BigOperators

/-- Pooled point counts live at leaves. Zero-length forks permit arbitrary arity;
    an internal observation can be represented by a zero-length leaf. -/
inductive PoolTree where
  | leaf (capacity : ℕ)
  | edge (length : ℕ) (child : PoolTree)
  | fork (left right : PoolTree)
  deriving DecidableEq

def mass : PoolTree → ℕ
  | .leaf c => c
  | .edge _ t => mass t
  | .fork t u => mass t + mass u

/-- Each individual count at a location can be assigned to either sample. -/
def Choice : PoolTree → Type
  | .leaf c => Fin (c + 1)
  | .edge _ t => Choice t
  | .fork t u => Choice t × Choice u

instance choiceFintype : (t : PoolTree) → Fintype (Choice t)
  | .leaf c => inferInstanceAs (Fintype (Fin (c + 1)))
  | .edge _ t => choiceFintype t
  | .fork t u =>
    letI : Fintype (Choice t) := choiceFintype t
    letI : Fintype (Choice u) := choiceFintype u
    inferInstanceAs (Fintype (Choice t × Choice u))

def selected : (t : PoolTree) → Choice t → ℕ
  | .leaf _, a => a.val
  | .edge _ t, a => selected t a
  | .fork t u, a => selected t a.1 + selected u a.2

/-- For a balanced pool of size 2n, this is n times the tree KR distance. -/
def score : (t : PoolTree) → Choice t → ℕ
  | .leaf _, _ => 0
  | .edge l t, a => score t a + l * Nat.dist (2 * selected t a) (mass t)
  | .fork t u, a => score t a.1 + score u a.2

noncomputable def feasible (t : PoolTree) (k : ℕ) : Finset (Choice t) :=
  Finset.univ.filter (fun a => selected t a = k)

noncomputable def maximum (t : PoolTree) (k : ℕ) : ℕ :=
  (feasible t k).sup (score t)

noncomputable def splitBudgets (t u : PoolTree) (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter (fun i => i ≤ mass t ∧ k - i ≤ mass u)

/-- The exact tree-knapsack recurrence; impossible budgets have value zero,
    and are filtered out when used by a fork. -/
noncomputable def dp : PoolTree → ℕ → ℕ
  | .leaf _, _ => 0
  | .edge l t, k => if k ≤ mass t then dp t k + l * Nat.dist (2 * k) (mass t) else 0
  | .fork t u, k => (splitBudgets t u k).sup (fun i => dp t i + dp u (k - i))

noncomputable def normalized (t : PoolTree) (n : ℕ) (a : Choice t) : ℚ :=
  (score t a : ℚ) / (maximum t n : ℚ)

def starScore {ι : Type*} [Fintype ι] (c a : ι → ℕ) : ℕ :=
  ∑ i, Nat.dist (2 * a i) (c i)

def StarFeasible {ι : Type*} [Fintype ι] (c : ι → ℕ) (n : ℕ) (a : ι → ℕ) : Prop :=
  (∀ i, a i ≤ c i) ∧ ∑ i, a i = n

def BalancedPartition {ι : Type*} [Fintype ι] (c : ι → ℕ) (n : ℕ) : Prop :=
  ∃ s : Finset ι, ∑ i ∈ s, c i = n

def cutResidual {ι κ : Type*} [Fintype κ] (c a : ι → ℕ)
    (cuts : κ → Finset ι) (lengths : κ → ℕ) : ℕ :=
  ∑ e, lengths e * Nat.dist (2 * ∑ i ∈ cuts e, a i) (∑ i ∈ cuts e, c i)

def cutBound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℕ) (lengths : κ → ℕ) : ℕ := (∑ e, lengths e) * ∑ i, c i

end ConditionalKR
-- END SHARED DEFINITIONS

namespace ConditionalKRChallenge

open ConditionalKR
open scoped BigOperators

-- Theorem 1
theorem no_reference_only_scale
    (s : ℝ → ℝ)
    (positive : ∀ a : ℝ, 0 < a → 0 < s a)
    (extension : ∀ a b : ℝ, 0 < a → a ≤ b → s a = s b)
    (homogeneous : ∀ a c : ℝ, 0 < a → 0 < c → s (c * a) = c * s a) : False := by
  sorry

-- Theorem 2
theorem dp_correct (t : PoolTree) (k : ℕ) : dp t k = maximum t k := by
  sorry

-- Theorem 3(a)
theorem normalized_bounds (t : PoolTree) (n : ℕ) (a : Choice t)
    (ha : selected t a = n) : 0 ≤ normalized t n a ∧ normalized t n a ≤ 1 := by
  sorry

-- Theorem 3(b)
theorem normalized_attained (t : PoolTree) (n : ℕ) (hn : n ≤ mass t)
    (hm : maximum t n ≠ 0) :
    ∃ a : Choice t, selected t a = n ∧ normalized t n a = 1 := by
  sorry

-- Theorem 3(c)
theorem unique_sharp_denominator (t : PoolTree) (n : ℕ) (hn : n ≤ mass t)
    (d : ℚ) (hd : 0 < d)
    (upper : ∀ a : Choice t, selected t a = n → (score t a : ℚ) / d ≤ 1)
    (sharp : ∃ a : Choice t, selected t a = n ∧ (score t a : ℚ) / d = 1) :
    d = (maximum t n : ℚ) := by
  sorry

-- Lemma 4(1), score
theorem subdivision_score (l₁ l₂ : ℕ) (t : PoolTree) (a : Choice t) :
    score (.edge (l₁ + l₂) t) a = score (.edge l₁ (.edge l₂ t)) a := by
  sorry

-- Lemma 4(2), score
theorem empty_branch_score (l : ℕ) (t : PoolTree) (a : Choice t) :
    score (.fork t (.edge l (.leaf 0))) (a, (0 : Fin 1)) = score t a := by
  sorry

-- Lemma 4(3)
theorem reverse_split (n c x : ℕ) (hc : c ≤ 2 * n) (hx : x ≤ c)
    (hxn : x ≤ n) (hother : n - x ≤ 2 * n - c) :
    Nat.dist (2 * (n - x)) (2 * n - c) = Nat.dist (2 * x) c := by
  sorry

-- Lemma 4(4)
theorem common_scale_ratio (a b q : ℚ) (hq : q ≠ 0) :
    (q * a) / (q * b) = a / b := by
  sorry

-- Lemma 4(1), maximum and ratio
theorem subdivision_invariant (l₁ l₂ : ℕ) (t : PoolTree) (k : ℕ) (a : Choice t) :
    maximum (.edge (l₁ + l₂) t) k = maximum (.edge l₁ (.edge l₂ t)) k ∧
    normalized (.edge (l₁ + l₂) t) k a = normalized (.edge l₁ (.edge l₂ t)) k a := by
  sorry

-- Lemma 4(2), maximum and ratio
theorem empty_extension_invariant (l : ℕ) (t : PoolTree) (k : ℕ) (a : Choice t) :
    maximum (.fork t (.edge l (.leaf 0))) k = maximum t k ∧
    normalized (.fork t (.edge l (.leaf 0))) k (a, (0 : Fin 1)) = normalized t k a := by
  sorry

-- Theorem 5(a)
theorem star_upper_and_equality {ι : Type*} [Fintype ι]
    (c a : ι → ℕ) (ha : ∀ i, a i ≤ c i) :
    starScore c a ≤ ∑ i, c i ∧
      (starScore c a = ∑ i, c i ↔ ∀ i, a i = 0 ∨ a i = c i) := by
  sorry

-- Theorem 5(b)
theorem star_partition_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℕ) (n : ℕ) :
    (∃ a : ι → ℕ, StarFeasible c n a ∧ starScore c a = ∑ i, c i) ↔
      BalancedPartition c n := by
  sorry

-- Theorem 6(a)
theorem cutResidual_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c a : ι → ℕ) (cuts : κ → Finset ι) (lengths : κ → ℕ)
    (ha : ∀ i, a i ≤ c i) : cutResidual c a cuts lengths ≤ cutBound c lengths := by
  sorry

-- Theorem 6(b)
theorem amplified_partition_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (c : ι → ℕ) (n : ℕ) (cuts : κ → Finset ι) (lengths : κ → ℕ) :
    (∃ a : ι → ℕ, StarFeasible c n a ∧
      (cutBound c lengths + 1) * (∑ i, c i) ≤
        (cutBound c lengths + 1) * starScore c a + cutResidual c a cuts lengths) ↔
      BalancedPartition c n := by
  sorry

end ConditionalKRChallenge
