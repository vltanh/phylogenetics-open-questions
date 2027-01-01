module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

structure FinLaw (α : Type) where
  support : Finset α
  weight : α → ℝ
  pos : ∀ x ∈ support, 0 < weight x
  mass : ∑ x ∈ support, weight x = 1

def FinLaw.avg {α : Type} (P : FinLaw α) (g : α → ℝ) : ℝ :=
  ∑ x ∈ P.support, P.weight x * g x

def FinLaw.cavg {α : Type} (P : FinLaw α) (g : α → ℂ) : ℂ :=
  ∑ x ∈ P.support, (P.weight x : ℂ) * g x

def describes {d : ℕ} (P : FinLaw (Level (d+1))) (F : Family d) (h : ℕ)
    (xs : Level (d+1)) : Prop := ∀ g, F h xs g = P.avg g

theorem finite_representation {d b H h : ℕ} {F : Family d}
    (hp : independent F b H) (hh : H ≤ h) (xs : Level (d+1)) :
    ∃ P, describes P F h xs := by
  sorry

theorem occurrence_iff {d h : ℕ} {F : Family d} {i : Fin (d+1)}
    {P : FinLaw (Level (d+1))} (hP : describes P F h [i]) (y : Level (d+1)) :
    occurs F h i y ↔ y ∈ P.support := by
  sorry

end CriticalCensus
