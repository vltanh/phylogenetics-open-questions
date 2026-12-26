module

public import LevelTwoMarkers.SortDefs

@[expose] public noncomputable section

namespace LevelTwoMarkers

open Finset
open scoped Classical

def voteMass {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (z : Ω → Option Bool) (b : Bool) : ℝ :=
  ∑ x, if z x = some b then p x else 0

def voteCount {k : ℕ} (z : Fin k → Option Bool) (b : Bool) : ℕ :=
  (univ.filter fun i => z i = some b).card

def failureMass {Ω : Type} [Fintype Ω] {k : ℕ} (p : Fin k → Ω → ℝ)
    (success : (Fin k → Ω) → Prop) : ℝ :=
  ∑ x, if success x then 0 else ∏ i, p i (x i)

def Reliable {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (z : Ω → Option Bool) (ρ η : ℝ) : Prop :=
  let c := voteMass p z true
  let b := voteMass p z false
  ρ ≤ c + b ∧ (1/2 + η) * (c + b) ≤ c

end LevelTwoMarkers
