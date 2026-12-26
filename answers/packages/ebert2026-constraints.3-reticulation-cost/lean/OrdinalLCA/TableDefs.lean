module

public import OrdinalLCA.BlockDefs

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

abbrev Square (r : ℕ) := Fin r → Fin r → Bool
abbrev Side (r : ℕ) := Fin r ⊕ Fin r
abbrev Taxa (r : ℕ) := Option (Side r)

def table {r : ℕ} (A : Square r) (mode : Mode) : Problem (Taxa r) (Side r) where
  first _ := none
  second p := some p
  required p q := ∃ i j, p = .inr j ∧ q = .inl i ∧ A i j = true
  forbidden p q := ∃ i j, p = .inr j ∧ q = .inl i ∧ A i j = false
  mode := mode

def entropyBound (leaves cost : ℕ) : ℕ :=
  (2*(leaves+cost)+1) ^ (1+leaves+6*(leaves+cost))

end OrdinalLCA
