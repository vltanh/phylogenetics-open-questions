import Mathlib

/-! Standalone Palomar challenge. Intentional proof placeholders occur only here. -/

-- BEGIN SHARED DEFINITIONS
namespace WeightedCluster

abbrev Hierarchy (N : ℕ) := Fin N → Set ℕ

def cherry : Set ℕ := {x | x ≤ 1}

structure Valid {N : ℕ} (T : Hierarchy N) : Prop where
  bounded : ∀ r x, x ∈ T r → x ≤ N
  nontrivial : ∀ r, ∃ x y, x ≠ y ∧ x ∈ T r ∧ y ∈ T r
  injective : Function.Injective T
  ordered : ∀ r s, r < s → T r ⊆ T s ∨ Disjoint (T r) (T s)
  root : ∀ r, r.val + 1 = N → T r = {x | x ≤ N}

def Contains {N : ℕ} (C : Set ℕ) (T : Hierarchy N) : Prop :=
  ∃ r, T r = C

structure NNIEdge {N : ℕ} (T U : Hierarchy N) where
  valid_left : Valid T
  valid_right : Valid U
  lower : Fin N
  upper : Fin N
  consecutive : lower.val + 1 = upper.val
  changed : T lower ≠ U lower
  old_below : T lower ⊆ T upper
  new_below : U lower ⊆ T upper
  unchanged : ∀ r, r ≠ lower → U r = T r

structure RankEdge {N : ℕ} (T U : Hierarchy N) where
  valid_left : Valid T
  valid_right : Valid U
  lower : Fin N
  upper : Fin N
  consecutive : lower.val + 1 = upper.val
  disjoint : Disjoint (T lower) (T upper)
  swapped : ∀ r, U r = T (Equiv.swap lower upper r)

/-- A finite walk records its exact NNI and rank-move counts.  `allow` constrains
all its vertices, so `Walk (Contains cherry)` means genuine cherry preservation. -/
inductive Walk {N : ℕ} (allow : Hierarchy N → Prop) :
    Hierarchy N → Hierarchy N → ℕ → ℕ → Prop
  | nil {T} : Valid T → allow T → Walk allow T T 0 0
  | nni {T U V a b} : allow T → NNIEdge T U →
      Walk allow U V a b → Walk allow T V (a + 1) b
  | rank {T U V a b} : allow T → RankEdge T U →
      Walk allow U V a b → Walk allow T V a (b + 1)

def cost (ρ : ℝ) (a b : ℕ) : ℝ := (a : ℝ) + ρ * (b : ℝ)

def Unrestricted {N : ℕ} (T : Hierarchy N) : Prop := True

def pRaw (j r x : ℕ) : Prop :=
  (r ≤ j ∧ 2 ≤ x ∧ x ≤ r + 2) ∨
  (r = j + 1 ∧ x ≤ 1) ∨ (j + 1 < r ∧ x ≤ r)

def qRaw (j r x : ℕ) : Prop :=
  (r < j ∧ 2 ≤ x ∧ x ≤ r + 2) ∨
  (r = j ∧ x ≤ 1) ∨
  (r = j + 1 ∧ 2 ≤ x ∧ x ≤ j + 2) ∨
  (j + 1 < r ∧ x ≤ r)

def hRaw (j r x : ℕ) : Prop :=
  (r ≤ j ∧ 2 ≤ x ∧ x ≤ r + 2) ∨
  (r = j + 1 ∧ (x = 0 ∨ (2 ≤ x ∧ x ≤ j + 2))) ∨
  (j + 1 < r ∧ x ≤ r)

def iRaw (j r x : ℕ) : Prop :=
  (r < j ∧ 2 ≤ x ∧ x ≤ r + 2) ∨
  (r = j ∧ (x = 0 ∨ (2 ≤ x ∧ x ≤ j + 1))) ∨
  (r = j + 1 ∧ (x = 0 ∨ (2 ≤ x ∧ x ≤ j + 2))) ∨
  (j + 1 < r ∧ x ≤ r)

def P (k j : ℕ) : Hierarchy (k + 2) := fun r => {x | pRaw j (r.val + 1) x}
def Q (k j : ℕ) : Hierarchy (k + 2) := fun r => {x | qRaw j (r.val + 1) x}
def H (k j : ℕ) : Hierarchy (k + 2) := fun r => {x | hRaw j (r.val + 1) x}
def I (k j : ℕ) : Hierarchy (k + 2) := fun r => {x | iRaw j (r.val + 1) x}

def source (k : ℕ) : Hierarchy (k + 2) := P k k
def target (k : ℕ) : Hierarchy (k + 2) := P k 0

noncomputable def badValue {N : ℕ} (T : Hierarchy N) : ℝ := by
  classical
  exact ∑ r : Fin N, if 0 ∈ T r then (0 : ℝ) else 1

noncomputable def cherryValue {N : ℕ} (T : Hierarchy N) : ℝ := by
  classical
  exact ∑ r : Fin N, if T r = cherry then (r.val : ℝ) + 1 else 0

/-- The obstruction is stronger than failure of the all-geodesics definition:
there is a finite unrestricted walk strictly cheaper than every preserving walk. -/
def Obstruction (ρ : ℝ) (k : ℕ) : Prop :=
  ∃ a b, Walk Unrestricted (source k) (target k) a b ∧
    ∀ c d, Walk (Contains cherry) (source k) (target k) c d →
      cost ρ a b < cost ρ c d

end WeightedCluster
-- END SHARED DEFINITIONS

namespace WeightedClusterChallenge
open WeightedCluster

/-- Lemma 1: P family validity. -/
theorem valid_P (k j : ℕ) (hj : j ≤ k) : Valid (P k j) := by
  sorry

/-- Lemma 1: Q family validity. -/
theorem valid_Q (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) : Valid (Q k j) := by
  sorry

/-- Lemma 1: H family validity. -/
theorem valid_H (k j : ℕ) (hj : j ≤ k) : Valid (H k j) := by
  sorry

/-- Lemma 1: I family validity. -/
theorem valid_I (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) : Valid (I k j) := by
  sorry

/-- Lemma 1: common cherry in P. -/
theorem contains_P (k j : ℕ) (hj : j ≤ k) : Contains cherry (P k j) := by
  sorry

/-- Lemma 1: common cherry in Q. -/
theorem contains_Q (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    Contains cherry (Q k j) := by
  sorry

/-- Lemma 2: explicit preserving path. -/
theorem preserving_walk (k : ℕ) :
    Walk (Contains cherry) (source k) (target k) k k := by
  sorry

/-- Lemma 3: explicit unrestricted shortcut. -/
theorem shortcut_walk (k : ℕ) :
    Walk Unrestricted (source k) (target k) (2 * k + 2) 0 := by
  sorry

/-- Lemma 4: all-path move-count lower bounds. -/
theorem preserving_counts (k a b : ℕ)
    (p : Walk (Contains cherry) (source k) (target k) a b) : k ≤ a ∧ k ≤ b := by
  sorry

/-- Lemma 4: cost lower bound. -/
theorem preserving_lower (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (a b : ℕ)
    (p : Walk (Contains cherry) (source k) (target k) a b) :
    (k : ℝ) * (ρ + 1) ≤ cost ρ a b := by
  sorry

/-- Lemma 4: exact preserving minimum. -/
theorem preserving_exact (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IsLeast {w : ℝ | ∃ a b, Walk (Contains cherry) (source k) (target k) a b ∧
      w = cost ρ a b} ((k : ℝ) * (ρ + 1)) := by
  sorry

/-- Theorem 5: finite-k obstruction. -/
theorem obstruction_of_gap (k : ℕ) (ρ : ℝ) (hρ : 1 < ρ)
    (hk : 2 < (k : ℝ) * (ρ - 1)) : Obstruction ρ k := by
  sorry

/-- Theorem 5: every rank weight above one. -/
theorem high_weight_cluster_failure (ρ : ℝ) (hρ : 1 < ρ) :
    ∃ k : ℕ, 1 ≤ k ∧ Obstruction ρ k := by
  sorry

/-- Corollary 6: additive penalty. -/
theorem additive_gap (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (a b : ℕ)
    (p : Walk (Contains cherry) (source k) (target k) a b) :
    (k : ℝ) * (ρ - 1) - 2 ≤ cost ρ a b - cost ρ (2 * k + 2) 0 := by
  sorry

/-- Corollary 6: arbitrary prescribed penalty. -/
theorem arbitrarily_large_gap (ρ M : ℝ) (hρ : 1 < ρ) :
    ∃ k : ℕ, 1 ≤ k ∧
      Walk Unrestricted (source k) (target k) (2 * k + 2) 0 ∧
      ∀ a b, Walk (Contains cherry) (source k) (target k) a b →
        M < cost ρ a b - cost ρ (2 * k + 2) 0 := by
  sorry

/-- Corollary 6: finite-k ratio bound. -/
theorem ratio_bound (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (a b : ℕ)
    (p : Walk (Contains cherry) (source k) (target k) a b) :
    (ρ + 1) / 2 - (ρ + 1) / (2 * (k : ℝ) + 2) ≤
      cost ρ a b / (2 * (k : ℝ) + 2) := by
  sorry

theorem unrestricted_counts (k a b : ℕ)
    (p : Walk Unrestricted (source k) (target k) a b) :
    k ≤ a ∧ (k ≤ b ∨ 2 * k + 2 ≤ a + b) := by
  sorry

theorem unrestricted_exact (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IsLeast {w : ℝ | ∃ a b, Walk Unrestricted (source k) (target k) a b ∧
      w = cost ρ a b} (min ((k : ℝ) * (ρ + 1)) (2 * (k : ℝ) + 2)) := by
  sorry

theorem obstruction_iff (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Obstruction ρ k ↔ 2 < (k : ℝ) * (ρ - 1) := by
  sorry

end WeightedClusterChallenge
