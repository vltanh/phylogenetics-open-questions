module
public import DiscoCount.Defs

@[expose] public noncomputable section

namespace DiscoCount

/-- The independent survival units are AB, C, D and EF. -/
def blockIndex : Fin 6 → Fin 4 := ![0, 0, 1, 2, 3, 3]

def blockLeaves (S : Finset (Fin 4)) : Finset (Fin 6) :=
  Finset.univ.filter fun i => blockIndex i ∈ S

/-- Pair distance conditional on observing both leaves and retaining at least four. -/
def blockDistance (i j : Fin 6) : ℚ :=
  let masks := (Finset.univ : Finset (Fin 4)).powerset.filter
    fun S => i ∈ blockLeaves S ∧ j ∈ blockLeaves S ∧ 4 ≤ (blockLeaves S).card
  let mass := maskMass (fun _ : Fin 4 => 1/4)
  (∑ S ∈ masks, mass S * caterpillarDistance attach6 (blockLeaves S) i j) /
    (∑ S ∈ masks, mass S)

/-- Edge count on the tree whose cherries are AB, CD and EF. -/
def threeCherryDistance (i j : Fin 6) : ℕ :=
  if i = j then 0 else if i.val / 2 = j.val / 2 then 2 else 4

def threeCherryBme (D : Fin 6 → Fin 6 → ℚ) : ℚ :=
  ∑ i, ∑ j, if i < j then D i j / (2 : ℚ) ^ (threeCherryDistance i j - 1) else 0

end DiscoCount
