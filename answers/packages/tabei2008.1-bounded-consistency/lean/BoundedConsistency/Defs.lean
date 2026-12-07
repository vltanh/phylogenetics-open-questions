module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace BoundedConsistency

variable {m k n a p : ℕ}

abbrev Table (rows columns : ℕ) := Fin rows → Fin columns → ℝ

def DoublySubstochastic (A : Table m n) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j ≤ 1) ∧ (∀ j, ∑ i, A i j ≤ 1)

noncomputable def cut (τ : ℝ) (A : Table m n) : Table m n := by
  classical
  exact fun i j => if τ ≤ A i j then A i j else 0

noncomputable def rowWidth (τ : ℝ) (A : Table m n) (i : Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => τ ≤ A i j)).card

noncomputable def columnWidth (τ : ℝ) (A : Table m n) (j : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => τ ≤ A i j)).card

noncomputable def product (A : Table m k) (B : Table k n) : Table m n :=
  fun i j => ∑ r, A i r * B r j

noncomputable def joinOn
    (A : Table m k) (B : Table k n) (i : Fin m) (j : Fin n) : ℝ := by
  classical
  exact ∑ r ∈ Finset.univ.filter (fun r => A i r ≠ 0 ∧ B r j ≠ 0),
    A i r * B r j

noncomputable def maskedCut (τ : ℝ) (prior update : Table m n) : Table m n := by
  classical
  exact fun i j => if prior i j ≠ 0 then cut τ update i j else 0

noncomputable def weight (floor : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if floor ≤ x then x else 0

noncomputable def scatter
    (length : Fin a → ℕ) (column : ∀ r, Fin (length r) → Fin p)
    (pair : ∀ r, Table (length r) (length r))
    (floor : ℝ) (separation : ℕ) (u v : Fin p) : ℝ := by
  classical
  exact (if u.val + separation ≤ v.val then
    ∑ r, ∑ i : Fin (length r), ∑ j : Fin (length r),
      if i < j ∧ column r i = u ∧ column r j = v then weight floor (pair r i j) else 0
    else 0) / a

noncomputable def gather
    (length : Fin a → ℕ) (lookup : ∀ r, Fin p → Option (Fin (length r)))
    (pair : ∀ r, Table (length r) (length r))
    (floor : ℝ) (separation : ℕ) (u v : Fin p) : ℝ := by
  classical
  exact (if u.val + separation ≤ v.val then
    ∑ r, match lookup r u, lookup r v with
      | some i, some j => if i < j then weight floor (pair r i j) else 0
      | _, _ => 0
    else 0) / a

end BoundedConsistency
