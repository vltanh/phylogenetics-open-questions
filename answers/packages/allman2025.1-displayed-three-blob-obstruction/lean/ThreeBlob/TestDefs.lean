module

public import ThreeBlob.MetricDefs

@[expose] public section

namespace ThreeBlob

open Network

abbrev Distances := ℚ × ℚ × ℚ

def twiceArm (d : Distances) (i : Port) : ℚ :=
  if i = 0 then d.1 + d.2.1 - d.2.2 else
    if i = 1 then d.1 + d.2.2 - d.2.1 else d.2.1 + d.2.2 - d.1

def cartesian (rows : List Distances) : Bool :=
  decide (∀ i j : Port, i ≠ j → ∀ a ∈ rows, ∀ b ∈ rows, ∃ c ∈ rows,
    twiceArm c i = twiceArm a i ∧ twiceArm c j = twiceArm b j)

noncomputable def readTriple (d : Distances) : Triplet := (d.1,d.2.1,d.2.2)

end ThreeBlob
