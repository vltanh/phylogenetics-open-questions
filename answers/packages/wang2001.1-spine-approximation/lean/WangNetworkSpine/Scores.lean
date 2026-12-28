module

public import WangNetworkSpine.Common
public import WangNetworkSpine.Plans

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h r : ℕ} {M : Matrix n m} {P Q R C : Sites m}
  {F S U T A B : Finset (Sites m)} {x y : Fin m}

def chargeBound (r k : ℕ) := (2*k + 3*r^2 + 15*r - 1) / (18*r)

def certBound (M : Matrix n m) (parts T : Finset (Sites m)) (r k : ℕ) :=
  max (lowerBound M parts)
    (max (if aggregate M parts = 0 then 0 else aggregate M parts + 1)
      (max T.card (max r (chargeBound r k))))

def span (parts : Finset (Sites m)) := ∑ C ∈ nontrivial parts, C.card

end
end WangNetworkSpineChallenge
