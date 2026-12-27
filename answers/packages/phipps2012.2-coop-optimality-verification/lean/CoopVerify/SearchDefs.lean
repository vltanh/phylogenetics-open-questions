module

public import CoopVerify.CoreDefs
public import CoopVerify.ProfileDefs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

variable {M V E I : Type}

/-- All summaries of legal joins, with possible repetitions. -/
def Sample (w : M → List Bits) (join : (M → Reading) → Prop) (code : I → M → Reading) :=
  ∀ t, (∃ i, code i = t) ↔ join t ∧
    ∃ start : M → Bits, ∃ update : M → List Bits,
      (∀ j, List.Forall₂ allowed (w j) (update j)) ∧ (∀ j, effort (update j) ≤ 2) ∧
      (fun j => readBits (start j) (update j)) = t

structure Layout (V M : Type) where
  first : M → V
  last : M → V
  join : (M → Reading) → Prop
  pins : (M → Reading) → (V → Bool) → Prop

def Layout.fits (Q : Layout V M) (w : M → List Bits) (H : Supply V E) (r : M → List E) :=
  (∀ j, Journey H (Q.first j) (r j) (Q.last j)) ∧
  Panel w Q.join (fun t => ∃ c, Q.pins t c ∧
    ∀ j, ∀ s ∈ (t j).states, delta s.1 (c (Q.first j)) + H.changes c (r j) +
      delta (c (Q.last j)) s.2 = delta s.1 s.2)

end
end CoopVerify
