module

public import StrictTransfer.Defs

@[expose] public section

namespace StrictTransfer
open Finset

variable {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k)

/-- Times increase into the past. Each endpoint must be strictly inside its edge. -/
def Timed (birth : V → ℕ) (date : Fin k → ℕ) : Prop :=
  StrictMono birth ∧ StrictMono date ∧
    ∀ i x, Touch w i x → birth x < date i ∧ ∀ y, x < y → date i < birth y

def tick (H : ℕ) (i : Fin k) := H*i.val + H

def liftGap (H : ℕ) (rank gap : V → ℕ) (x : V) := H*gap x + rank x

end StrictTransfer
