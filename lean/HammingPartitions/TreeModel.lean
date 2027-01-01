module

public import HammingPartitions.Model

/-! Symmetric evolution as independent edge refreshes. Paths list the edges
from a leaf towards the root. The origin none represents the root itself. -/

@[expose] public noncomputable section

namespace HammingPartitions

open Classical

variable {m n e k r : ℕ}

abbrev Column (n r : ℕ) := Fin n → Fin r

def iid (k : ℕ) (q : Column n r → ℝ) (x : Alignment n k r) : ℝ :=
  ∏ t, q (fun i => x i t)

def symmetric (q : Column n r → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin r)) (x : Column n r), q (σ ∘ x) = q x

def past (order : Fin m → Fin n) (i : Fin m) (y : Column m r)
    (x : Column n r) : Prop := ∀ j, j < i → x (order j) = y j

def freshLaw (q : Column n r → ℝ) (order : Fin m → Fin n) (δ : ℝ) : Prop :=
  ∀ (i : Fin m) (y : Column m r) (a : Fin r),
    δ * mass q (past order i y) ≤
      mass q (fun x => past order i y x ∧ x (order i) = a)

abbrev Paths (n e : ℕ) := Fin n → List (Fin e)
abbrev Mask (e : ℕ) := Fin e → Bool
abbrev Colors (e r : ℕ) := Option (Fin e) → Fin r

def maskMass (u : Fin e → ℝ) (b : Mask e) : ℝ :=
  ∏ j, if b j then u j else 1 - u j

def origin (path : Paths n e) (b : Mask e) (i : Fin n) : Option (Fin e) :=
  (path i).find? b

def columnLaw (path : Paths n e) (u : Fin e → ℝ) (r : ℕ) (x : Column n r) : ℝ :=
  ∑ b, maskMass u b *
    mass (fun _ : Colors e r => (Fintype.card (Colors e r) : ℝ)⁻¹)
      (fun c => c ∘ origin path b = x)

/-- Each selected tip has an initial path segment disjoint from earlier paths.
It contains a refresh with probability at least τ. -/
def freshPaths (path : Paths n e) (u : Fin e → ℝ)
    (order : Fin m → Fin n) (τ : ℝ) : Prop :=
  ∀ i, ∃ A B : List (Fin e), path (order i) = A ++ B ∧
    (∀ j, j < i → ∀ a ∈ A, a ∉ path (order j)) ∧
      τ ≤ 1 - ∏ a ∈ A.toFinset, (1 - u a)

end HammingPartitions
