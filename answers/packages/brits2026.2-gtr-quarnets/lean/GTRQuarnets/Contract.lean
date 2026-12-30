module

public import GTRQuarnets.Trinet

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {d : ℕ}

theorem contract_unit {b : Spectrum d} (L R : Trinet d) (hb : ∀ h, b h = 1) :
    contract L R b = join L R := by
  funext i j k l
  simp [contract, join, hb]

variable {L R : Trinet d}

theorem UnitPairs.left_end (hR : UnitPairs R) (L : Trinet d) (i j k : Mode d) :
    join L R i j k 0 = L i j k := by
  simp [join, hR.2.1, mul_ite]

theorem UnitPairs.left_other (hR : UnitPairs R) (L : Trinet d) (i j k : Mode d) :
    join L R i j 0 k = L i j k := by
  simp [join, hR.2.2, mul_ite]

theorem UnitPairs.right_end (hL : UnitPairs L) (R : Trinet d) (i k l : Mode d) :
    join L R i 0 k l = R k l i := by
  simp [join, hL.2.1, ite_mul]

theorem UnitPairs.right_other (hL : UnitPairs L) (R : Trinet d) (j k l : Mode d) :
    join L R 0 j k l = R k l j := by
  simp [join, hL.2.2, ite_mul]

theorem crossing_contract (hL : UnitPairs L) (hR : UnitPairs R) :
    Across (fun i j k l => join L R i k j l) := by
  intro i j k l
  simp only [hR.left_end, hL.right_end]
  rfl

namespace Across

variable (hL : UnitPairs L) (hR : UnitPairs R) (h : Across (join L R))

include hR h in
theorem expansion (i j k l : Mode d) :
    join L R i j k l = ∑ a, L i a k * L a j l := by
  simpa only [hR.left_end, hR.left_other] using h i j k l

include hL hR h in
theorem right_first (i j k : Mode d) : R k j i = L i j k := by
  rw [← hL.right_end R, expansion hR h]
  simp [hL.2.1, mul_ite]

include hL hR h in
theorem right_second (i j k : Mode d) : R i k j = L i j k := by
  rw [← hL.right_other R, expansion hR h]
  simp [hL.2.2, ite_mul]

include hL hR h in
theorem cycle : Cyclic L := by
  intro i j k
  rw [← right_first hL hR h, right_second hL hR h]

include hL hR h in
theorem diagonal (i j : Mode d) :
    ∑ a, L i i a * R j j a = ∑ a, L j i a * L i j a := by
  have cyc := cycle hL hR h
  change join L R i i j j = _
  rw [expansion hR h]
  apply Finset.sum_congr rfl
  intro a _
  rw [cyc i a j, ← cyc i j a]

end Across

theorem UnitPairs.reverse (hL : UnitPairs L) : UnitPairs (reverseLeaves L) := by
  refine ⟨?_, hL.2.2, hL.2.1⟩
  intro i j
  simp only [reverseLeaves, hL.1, eq_comm]

theorem join_reverse (L R : Trinet d) :
    join L (reverseLeaves R) = fun i j k l => join L R i j l k := rfl

end GTRQuarnets
