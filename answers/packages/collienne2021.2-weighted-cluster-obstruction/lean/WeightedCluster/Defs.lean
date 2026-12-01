import Mathlib

/-!
A ranked tree is represented by its clades in increasing rank order.
`Valid` is the maximal-hierarchy definition: N distinct nontrivial clades on
N+1 taxa, with the full taxon set last and ancestry compatible with rank.
The two move predicates are literal hierarchy versions of adjacent rank
exchange and contraction of a consecutive-rank internal edge.
-/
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
