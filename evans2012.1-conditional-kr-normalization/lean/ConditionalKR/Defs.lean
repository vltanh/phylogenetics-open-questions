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

instance choiceFintype (t : PoolTree) : Fintype (Choice t) := by
  induction t with
  | leaf c => exact inferInstanceAs (Fintype (Fin (c + 1)))
  | edge l t ih => exact ih
  | fork t u iht ihu =>
    letI : Fintype (Choice t) := iht
    letI : Fintype (Choice u) := ihu
    exact inferInstanceAs (Fintype (Choice t × Choice u))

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
