module

public import FixedTierMixing.SlotDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

/-- Distinct elementary proposals may have the same topology as destination. -/
structure Actions (V I : Type*) where
  menu : V → Finset I
  weight : V → I → ℝ
  next : V → I → V

variable {V I : Type*}

noncomputable def proposal [DecidableEq V] (a : Actions V I) : Kernel V :=
  fun x y => ∑ i ∈ a.menu x, if a.next x i = y then a.weight x i else 0

def neighbors [DecidableEq V] (a : Actions V I) (x : V) : Finset V :=
  ((a.menu x).image (a.next x)).erase x

def Samples [DecidableEq V] (a : Actions V I) (d : ℕ) (δ h : ℝ) : Prop :=
  (∀ x, (a.menu x).card ≤ d) ∧
  (∀ x, ∑ i ∈ a.menu x, a.weight x i = 1) ∧
  (∀ x, ∀ i ∈ a.menu x, δ ≤ a.weight x i) ∧
  (∀ x, h ≤ ∑ i ∈ (a.menu x).filter (fun j => a.next x j = x), a.weight x i) ∧
  ∀ x, ∀ i ∈ a.menu x, ∃ j ∈ a.menu (a.next x i), a.next (a.next x i) j = x

end FixedTierMixing
