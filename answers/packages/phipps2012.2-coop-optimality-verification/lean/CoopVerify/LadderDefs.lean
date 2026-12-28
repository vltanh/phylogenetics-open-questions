module

public import CoopVerify.Defs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

/-- The partner's port index in the next clockwise traversal from a port. -/
def liftPort {n : ℕ} (i j : Fin n) : ℕ :=
  if i < j then j.val else j.val + n

structure Runs (n b : ℕ) where
  mate : Fin n → Fin n
  back : Function.Involutive mate
  distinct : ∀ i, i ≠ mate i
  zone : Fin n → Fin b
  order : Monotone zone
  step : ∀ i j, i.val + 1 = j.val → zone i = zone j →
    liftPort i (mate i) < liftPort j (mate j)

abbrev PortKey (b : ℕ) := Fin b × Fin b × Bool

def opposite {b : ℕ} (a : PortKey b) : PortKey b :=
  (a.2.1, a.1, !a.2.2)

variable {n b : ℕ}

def Runs.key (R : Runs n b) (i : Fin n) : PortKey b :=
  (R.zone i, R.zone (R.mate i), decide (i < R.mate i))

def Runs.block (R : Runs n b) (a : PortKey b) :=
  univ.filter (fun i => R.key i = a)

end
end CoopVerify
