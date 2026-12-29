module

public import DirectRF.Defs

@[expose] public section

namespace DirectRF

open Finset

def overlap {V W K : Type} [DecidableEq K]
    (a : V → K) (b : W → K) (s : Finset V) (t : Finset W) : ℕ :=
  ∑ c ∈ s.image a ∩ t.image b,
    min (s.filter fun i => a i = c).card (t.filter fun j => b j = c).card

def charge {V W K : Type} [DecidableEq K]
    (a : V → K) (b : W → K) (s : Finset V) (t : Finset W)
    (ok : W → Prop) [DecidablePred ok] (weight : V → ℕ) : ℕ :=
  ∑ v ∈ s, if ∃ w ∈ t, ok w ∧ a v = b w then 0 else weight v

end DirectRF
