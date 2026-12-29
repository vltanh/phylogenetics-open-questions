module

public import CuttableEncoding.KernelDefs

set_option autoImplicit false

@[expose] public section

namespace CuttableEncoding

structure Poles (X : Type) where
  depth : X → ℕ
  share : X → X → ℕ
  order : X → X → Option Bool

namespace Poles

variable {X V W I : Type} (P Q : Poles X)

def Compare (a b : X) := ∃ t, P.order a b = some t

def Trace (r : Bool) (a b : X) :=
  P.depth a = Q.depth a ∧ P.depth b = Q.depth b ∧ P.share a b = Q.share a b ∧
    Q.order a b = (P.order a b).map (Kernel.Flip r)

def DistinctArms (a b c d : X) :=
  P.Compare a b ∧ P.Compare c d ∧
    ∀ x, x = a ∨ x = b → ∀ y, y = c ∨ y = d → ¬ P.Compare x y

def OpenCards :=
  (∀ a b c : X, ∃ r, ∀ x, x = a ∨ x = b ∨ x = c →
    ∀ y, y = a ∨ y = b ∨ y = c → P.Trace Q r x y) ∧
  ∀ a b c d : X, P.DistinctArms a b c d → (P.order a b = P.order c d ↔ Q.order a b = Q.order c d)

def ClosedCards (K : Kernel V I) (J : Kernel W I) (tag : X → I) :=
  ∀ a b c d : X, ∃ (e : V ⊕ I ≃ W ⊕ I) (f : I → Bool),
    (∀ x y, K.whole.Adj x y ↔ J.whole.Adj (e x) (e y)) ∧
    (∀ x, x = a ∨ x = b ∨ x = c ∨ x = d → K.Place J e f (tag x)) ∧
    (∀ x, x = a ∨ x = b ∨ x = c ∨ x = d →
      ∀ y, y = a ∨ y = b ∨ y = c ∨ y = d → tag x = tag y → P.Trace Q (f (tag x)) x y)

def Joined (K : Kernel V I) (J : Kernel W I) (tag : X → I) :=
  ∃ (e : V ≃ W) (f : I → Bool), (∀ x y, K.rest.Adj x y ↔ J.rest.Adj (e x) (e y)) ∧
    (∀ i b, e (K.pin i b) = J.pin i (Kernel.Flip (f i) b)) ∧
    ∀ x y, tag x = tag y → P.Trace Q (f (tag x)) x y

end Poles

end CuttableEncoding
