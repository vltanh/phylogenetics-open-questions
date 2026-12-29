module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Choose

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

namespace PhaseObstructions
open scoped Classical
open Finset
variable {R : Type} {m : ℕ}

def inevitable (rooted : Bool) (A : Matrix R m) (U : Finset R)
    (i j : Fin m) (g : Bool × Bool) : Prop :=
  (rooted = true ∧ g = (false,false)) ∨ ∃ r ∈ U, ∀ P, observed A P r i j g

def partialTest (rooted : Bool) (A : Matrix R m) (U : Finset R) : Prop :=
  ∀ i j, i ≠ j → ∃ g, ¬ inevitable rooted A U i j g

def localFit (rooted : Bool) (A : Matrix R m) (U : Finset R) (n : ℕ) : Prop :=
  ∀ V ⊆ U, V.card ≤ n → fits rooted A V

def equations (rooted : Bool) (A : Matrix R m) (U : Finset R) : Prop :=
  ∃ (P : Phase R m) (d : Fin m → Fin m → Bool), ∀ i j, i < j →
    (∃ g, ¬ inevitable rooted A U i j g ∧ (g.1 ^^ g.2) ≠ d i j) ∧
    ∀ r ∈ U, A r i = none → A r j = none → (P r i ^^ P r j) = d i j

def bucket (A : Matrix R m) (U : Finset R) (c : R → R) (a : R) : Finset R :=
  U.filter fun r => c r = a ∧ 2 ≤ (heterozygous A r).card

def separated (A : Matrix R m) (U : Finset R) (c : R → R) : Prop :=
  ∀ r ∈ U, ∀ s ∈ U, ∀ i j, i ≠ j → A r i = none → A r j = none →
    A s i = none → A s j = none → c r = c s

def bounded (A : Matrix R m) (U : Finset R) (c : R → R) (h : ℕ) : Prop :=
  ∀ a, ((bucket A U c a).image (heterozygous A)).card ≤ h

def minimalBad (rooted : Bool) (A : Matrix R m) (W : Finset R) : Prop :=
  ¬fits rooted A W ∧ ∀ V, V ⊂ W → fits rooted A V

def rowSearch [DecidableEq R] (rooted : Bool) (A : Matrix R m) :
    ℕ → Finset R → Prop
  | 0, U => fits rooted A U
  | k + 1, U => fits rooted A U ∨
      ∀ W ⊆ U, minimalBad rooted A W → ∃ r ∈ W, rowSearch rooted A k (U.erase r)

end PhaseObstructions

namespace PhaseObstructionsChallenge
open PhaseObstructions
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

theorem solve_equations {R : Type} {m : ℕ} (rooted : Bool) (A : Matrix R m) (U : Finset R) :
    fits rooted A U ↔ equations rooted A U := by
  sorry

theorem overlap_criterion {R : Type} {m h : ℕ} (rooted : Bool) (A : Matrix R m)
    (U : Finset R) (c : R → R) (hs : separated A U c) (hb : bounded A U c h) :
    fits rooted A U ↔ localFit rooted A U (max 4 (3*h)) := by
  sorry

theorem minimal_bound {R : Type} {m h : ℕ} (rooted : Bool) (A : Matrix R m)
    (U W : Finset R) (c : R → R) (hs : separated A U c) (hb : bounded A U c h)
    (hw : W ⊆ U) (bad : minimalBad rooted A W) : W.card ≤ max 4 (3*h) := by
  sorry

theorem row_budget {R : Type} [DecidableEq R] {m : ℕ} (rooted : Bool)
    (A : Matrix R m) (U : Finset R) (k : ℕ) :
    rowSearch rooted A k U ↔ ∃ D : Finset R, D.card ≤ k ∧ fits rooted A (U \ D) := by
  sorry

end PhaseObstructionsChallenge
