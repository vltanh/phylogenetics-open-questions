module

public import FixedTierMixing.GrowthDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

def Live (A : ArcBag) (L : Finset ℕ) (c : ℕ) :=
  ∃ v ∈ L, Directed A c v

def Unsafe (A : ArcBag) (L : Finset ℕ) (a : ℕ) : Prop :=
  ∃ p c, (p,a) ∈ A ∧ (p,c) ∈ A ∧ ¬ Live A L c

noncomputable def hazards (A : ArcBag) (L : Finset ℕ) : Finset ℕ :=
  L.filter (Unsafe A L)

end FixedTierMixing
