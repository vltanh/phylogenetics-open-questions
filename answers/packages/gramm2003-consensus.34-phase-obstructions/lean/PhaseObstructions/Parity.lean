module
public import PhaseObstructions.Criterion
@[expose] public noncomputable section
namespace PhaseObstructions
open Finset
open scoped Classical
variable {R : Type} {m : ℕ} {A : Matrix R m} {U V : Finset R} {P Q : Phase R m} {r : R} {i j : Fin m} {rooted : Bool}

def seen (rooted : Bool) (A : Matrix R m) (U : Finset R) (P : Phase R m)
    (i j : Fin m) (g : Bool × Bool) : Prop :=
  (rooted = true ∧ g = (false,false)) ∨ ∃ r ∈ U, observed A P r i j g

theorem diagonal (hr : r ∈ U) (hi : A r i = none) (hj : A r j = none)
    {g : Bool × Bool} (hp : (P r i ^^ P r j) = (g.1 ^^ g.2)) :
    seen rooted A U P i j g :=
  .inr ⟨r,hr,(diag_obs hi hj).mpr hp⟩

theorem bool_unique {a b c : Bool} (h : a ≠ c) (k : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem shared (h : fitsPhase rooted A U P) (lt : i < j)
    {s : R} (hr : r ∈ U) (hi : A r i = none) (hj : A r j = none)
    (hs : s ∈ U) (si : A s i = none) (sj : A s j = none) :
    (P r i ^^ P r j) = (P s i ^^ P s j) := by
  obtain ⟨g,hg⟩ := h i j lt
  have h1 : (P r i ^^ P r j) ≠ (g.1 ^^ g.2) := fun eq => hg (diagonal hr hi hj eq)
  have h2 : (P s i ^^ P s j) ≠ (g.1 ^^ g.2) := fun eq => hg (diagonal hs si sj eq)
  exact bool_unique h1 h2

theorem required (h : fitsPhase rooted A U P) (lt : i < j)
    (hr : r ∈ U) (hi : A r i = none) (hj : A r j = none) {v : Bool}
    (ho : ∀ g : Bool × Bool, (g.1 ^^ g.2) = v → seen rooted A U P i j g) :
    (P r i ^^ P r j) = v := by
  obtain ⟨g,hg⟩ := h i j lt
  have h1 : (P r i ^^ P r j) ≠ (g.1 ^^ g.2) := fun eq => hg (diagonal hr hi hj eq)
  have h2 : v ≠ (g.1 ^^ g.2) := fun eq => hg (ho g eq.symm)
  exact bool_unique h1 h2

end PhaseObstructions
