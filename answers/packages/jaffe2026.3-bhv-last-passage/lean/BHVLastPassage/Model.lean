module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace BHVLastPassageDraft

noncomputable def fold {J : Type*} [Fintype J] (length : J → ℝ) (page : J) : ℝ :=
  2 * length page - ∑ j, length j

noncomputable def walk {J : Type*} [Fintype J]
    (length : ℕ → J → ℝ) (n : ℕ) (page : J) : ℝ :=
  ∑ i ∈ Finset.range n, fold (length i) page

def futureEvent {Ω : Type*} (atTime : Ω → ℕ → Prop) (n : ℕ) : Set Ω :=
  {sample | ∃ m, n ≤ m ∧ atTime sample m}

end BHVLastPassageDraft
