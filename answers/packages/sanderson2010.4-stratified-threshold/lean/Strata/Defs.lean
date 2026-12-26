module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

public section

namespace Strata

abbrev Matrix (n k : ℕ) := Fin k → Fin n → Bool

@[expose] def HasColor {n k : ℕ} (M : Matrix n k) (f : Fin n → Fin 4) (i : Fin k)
    (a : Fin 4) : Prop :=
  ∃ x, f x = a ∧ M i x = true

/-- A row crosses a coloring when it contains a taxon in every color. -/
@[expose] def Crosses {n k : ℕ} (M : Matrix n k) (f : Fin n → Fin 4) (i : Fin k) : Prop :=
  ∀ a, HasColor M f i a

@[expose] def Covers {n k : ℕ} (M : Matrix n k) (u : Fin 3 → Fin n) (i : Fin k) : Prop :=
  ∀ a, M i (u a) = true

/-- Crossing multiplicity counts locus indices. -/
@[expose] noncomputable def Good {n k : ℕ} (M : Matrix n k) (r : ℕ) : Prop := by
  classical
  exact ∀ f : Fin n → Fin 4, Function.Surjective f →
    r ≤ (Finset.univ.filter (Crosses M f)).card

@[expose] noncomputable def Triples {n k : ℕ} (M : Matrix n k) (r : ℕ) : Prop := by
  classical
  exact ∀ u : Fin 3 → Fin n, Function.Injective u →
    r ≤ (Finset.univ.filter (Covers M u)).card

@[expose] def IntersectFour {n k : ℕ} (M : Matrix n k) : Prop :=
  ∀ z : Fin 4 → Fin k, Function.Injective z → ∃ x : Fin n, ∀ j, M (z j) x = true

open scoped BigOperators

/-- Finite mass of an event, with the weights supplied by the sampling law. -/
@[expose] noncomputable def eventMass {Ω : Type*} [Fintype Ω]
    (weight : Ω → ℝ) (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, if event x then weight x else 0

/-- The histogram records multiplicities of complete rows. -/
@[expose] noncomputable def rowHist {R A : Type*} [Fintype R] (row : R → A) (a : A) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => row i = a)).card

section Overlap

variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

/-- Shared rows are sampled once, and the completion on each side has its own product law. -/
@[expose] noncomputable def overlapMass (shared : S → ℝ)
    (left : X → ℝ) (right : Y → ℝ) (matchesLeft : S → X → Prop) (matchesRight : S → Y → Prop) : ℝ :=
  by
    classical
    exact ∑ s, ∑ x, ∑ y,
      if matchesLeft s x ∧ matchesRight s y then shared s * left x * right y else 0

end Overlap
end Strata
