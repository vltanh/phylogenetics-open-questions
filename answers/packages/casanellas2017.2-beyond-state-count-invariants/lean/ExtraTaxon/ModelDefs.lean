module

public import ExtraTaxon.Defs

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace ExtraTaxon

variable {X S E : Type}

/-- Independent draws, one per block of the partition. -/
def law [Fintype X] (π : S → ℝ) (P : Setoid X) (χ : X → S) : ℝ :=
  if h : P ≤ Setoid.ker χ then
    ∏ B : Quotient P, π (Quotient.lift χ (fun _ _ hxy => h hxy) B)
  else 0

def modelSpace (X : Type) [Fintype X] (π : S → ℝ) : Submodule ℝ ((X → S) → ℝ) :=
  Submodule.span ℝ (Set.range (law (X := X) π))

/-- Descendant sets of a rooted tree, allowing subdivisions. -/
def hierarchy (A : E → Set X) : Prop :=
  (∀ x : X, ∃ e : E, A e = {x}) ∧ (∀ e, (A e).Nonempty) ∧
    ∀ e f, A e ⊆ A f ∨ A f ⊆ A e ∨ Disjoint (A e) (A f)

/-- A cut edge separates two labels exactly when one label is below it. -/
abbrev cutPartition (A : E → Set X) (g : E → Bool) : Setoid X :=
  Setoid.ker (fun x => fun e => g e = true ∧ x ∈ A e)

def bernoulli (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def maskWeight [Fintype E] (p : E → ℝ) (g : E → Bool) : ℝ :=
  ∏ e, bernoulli (p e) (g e)

def cutLaw [Fintype X] [Fintype E] (π : S → ℝ) (A : E → Set X) (p : E → ℝ) :
    (X → S) → ℝ :=
  ∑ g, maskWeight p g • law π (cutPartition A g)

/-- Homogeneous linear tests over all tree shapes and interior cut probabilities. -/
def modelTest [Fintype X] (π : S → ℝ) (L : ((X → S) → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ (E : Type) [Fintype E] (A : E → Set X), hierarchy A →
    ∀ p, (∀ e, 0 < p e ∧ p e < 1) → L (cutLaw π A p) = 0

def gridPoint (a : E → Bool) (e : E) : ℝ := if a e then 2/3 else 1/3

def blend (p : E → ℝ) (e : E) : ℝ := 3*p e - 1

def blockTree (P : Setoid X) : X ⊕ Quotient P → Set X
  | .inl x => {x}
  | .inr B => {x | Quotient.mk P x = B}

def cutBlocks (P : Setoid X) : X ⊕ Quotient P → Bool
  | .inl _ => false
  | .inr _ => true

def deterministic (g : E → Bool) (e : E) : ℝ := if g e then 1 else 0

/-- Moments of the stationary weights. -/
def powerSum [Fintype S] (π : S → ℝ) (k : ℕ) : ℝ := ∑ s, π s ^ k

def coarsen {P R : Setoid X} (h : P ≤ R) : Quotient P → Quotient R :=
  Quotient.map id (fun _ _ hxy => h hxy)

def multiplicity [Fintype X] {P R : Setoid X} (h : P ≤ R) (B : Quotient R) : ℕ :=
  (Finset.univ.filter (fun A => coarsen h A = B)).card

def jointGram [Fintype X] [Fintype S] (π : S → ℝ) (P Q : Setoid X) : ℝ :=
  ∏ B : Quotient (P ⊔ Q), powerSum π (multiplicity (P := P) le_sup_left B +
    multiplicity (P := Q) le_sup_right B)

end ExtraTaxon
