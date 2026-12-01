module
public import Mathlib

@[expose] public noncomputable section
namespace PhaseObstructions

/-- A missing bit denotes a heterozygous call. The input matrix has no missing data. -/
abbrev Matrix (R : Type*) (m : ℕ) := R → Fin m → Option Bool
abbrev Phase (R : Type*) (m : ℕ) := R → Fin m → Bool

variable {R : Type*} [DecidableEq R] {m : ℕ}

/-- The two haplotypes of a row are selected by the bit b. -/
def allele (A : Matrix R m) (P : Phase R m) (r : R) (j : Fin m) (b : Bool) : Bool :=
  (A r j).getD (if b then !(P r j) else P r j)

def heterozygous (A : Matrix R m) (r : R) : Finset (Fin m) :=
  Finset.univ.filter fun j => (A r j).isNone

def wide (A : Matrix R m) (r : R) : Prop := 3 ≤ (heterozygous A r).card

def observed (A : Matrix R m) (P : Phase R m) (r : R) (i j : Fin m)
    (g : Bool × Bool) : Prop :=
  ∃ b, (allele A P r i b, allele A P r j b) = g

def fitsPhase (rooted : Bool) (A : Matrix R m) (U : Finset R) (P : Phase R m) : Prop :=
  ∀ i j, i < j → ∃ g : Bool × Bool,
    ¬ ((rooted = true ∧ g = (false, false)) ∨ ∃ r ∈ U, observed A P r i j g)

def fits (rooted : Bool) (A : Matrix R m) (U : Finset R) : Prop :=
  ∃ P, fitsPhase rooted A U P

def respects (A : Matrix R m) (U : Finset R) (P Q : Phase R m) : Prop :=
  ∀ r ∈ U, wide A r → ∀ j ∈ heterozygous A r, Q r j = P r j

/-- A narrow row contributes only where its projection is independent of its phase. -/
def forced (rooted : Bool) (A : Matrix R m) (U : Finset R) (P : Phase R m)
    (i j : Fin m) (g : Bool × Bool) : Prop :=
  (rooted = true ∧ g = (false, false)) ∨
    ∃ r ∈ U, (wide A r ∨ (A r i).isSome = true ∨ (A r j).isSome = true) ∧ observed A P r i j g

def clean (rooted : Bool) (A : Matrix R m) (U : Finset R) (P : Phase R m) : Prop :=
  ∀ i j, i < j → ∃ g, ¬ forced rooted A U P i j g

def rankBound (rooted : Bool) : ℕ := if rooted then 3 else 4

def conflict (rooted : Bool) (A : Matrix R m) (U : Finset R) (P : Phase R m)
    (W : Finset R) : Prop :=
  W ⊆ U ∧ W.card ≤ rankBound rooted ∧ ¬ clean rooted A W P

/-- Fix every unused bit and set the first heterozygous bit of each wide row to false. -/
def plans [Fintype R] (A : Matrix R m) : Finset (Phase R m) := by
  classical
  exact Finset.univ.filter fun P =>
    ∀ r j, (¬ wide A r ∨ j ∉ heterozygous A r ∨
      (∀ i ∈ heterozygous A r, j ≤ i)) → P r j = false

def freeBits [Fintype R] (A : Matrix R m) : ℕ := by
  classical
  exact ∑ r : R, if wide A r then (heterozygous A r).card - 1 else 0

/-- Pick one conflict deterministically up to classical choice; branch on its rows. -/
def search (rooted : Bool) (A : Matrix R m) (P : Phase R m) :
    ℕ → Finset R → Prop
  | 0, U => clean rooted A U P
  | k + 1, U => by
    classical
    exact clean rooted A U P ∨
      (if h : ∃ W, conflict rooted A U P W then
        ∃ r ∈ Classical.choose h, search rooted A P k (U.erase r) else False)

def graphMatrix (v : ℕ) : Matrix (Fin v × Fin v) (v+1) :=
  fun e j => if j.val = v ∨ j.val = e.1.val ∨ j.val = e.2.val then none else some false

def twoColourable {v : ℕ} (E : Finset (Fin v × Fin v)) : Prop :=
  ∃ c : Fin v → Bool, ∀ e ∈ E, c e.1 ≠ c e.2

end PhaseObstructions

namespace PhaseObstructionsChallenge
open PhaseObstructions Filter Topology
open scoped BigOperators

theorem forced_criterion {R : Type} [DecidableEq R] {m : ℕ} (rooted : Bool)
    (A : Matrix R m) (U : Finset R) (P : Phase R m) :
    clean rooted A U P ↔ ∃ Q, respects A U P Q ∧ fitsPhase rooted A U Q := by
  sorry

theorem small_conflict {R : Type} [DecidableEq R] {m : ℕ} (rooted : Bool)
    (A : Matrix R m) (U : Finset R) (P : Phase R m) (h : ¬ clean rooted A U P) :
    ∃ W, conflict rooted A U P W := by
  sorry

theorem plan_count {R : Type} [Fintype R] [DecidableEq R] {m : ℕ} (A : Matrix R m) :
    (plans A).card = 2 ^ freeBits A := by
  sorry

theorem budget_algorithm {R : Type} [Fintype R] [DecidableEq R] {m : ℕ}
    (rooted : Bool) (A : Matrix R m) (k : ℕ) :
    (∃ P ∈ plans A, search rooted A P k Finset.univ) ↔
      ∃ D : Finset R, D.card ≤ k ∧ fits rooted A (Finset.univ \ D) := by
  sorry

theorem graph_restriction {v : ℕ} (rooted : Bool) (E : Finset (Fin v × Fin v))
    (h : ∀ e ∈ E, e.1 < e.2) :
    fits rooted (graphMatrix v) E ↔ twoColourable E := by
  sorry

theorem graph_repair {v : ℕ} (rooted : Bool) (E : Finset (Fin v × Fin v))
    (h : ∀ e ∈ E, e.1 < e.2) (k : ℕ) :
    (∃ D ⊆ E, Finset.card D ≤ k ∧ fits rooted (graphMatrix v) (E \ D)) ↔
      ∃ D ⊆ E, Finset.card D ≤ k ∧ twoColourable (E \ D) := by
  sorry
end PhaseObstructionsChallenge
