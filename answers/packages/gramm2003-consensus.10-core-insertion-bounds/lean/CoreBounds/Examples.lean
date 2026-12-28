module
public import CoreBounds.Bounds

/-! # An arbitrary-size weighted family

The quartet core has cost vector (0,M,M). Every additional leaf prefers the four
arm topologies (0,1,2,2), with mismatch costs (2,3,5,7). All other quartet costs
vanish. The exact optimum is 2m; either wrong core topology costs M+7m.
-/
@[expose] public section
namespace CoreBounds
open scoped BigOperators

 theorem example_arm_table : ∀ t : Fin 3, ∀ e : Fin 5,
    armCost (fun _ : Unit => exampleArm) () t e =
      (![![5,2,3,15,15], ![12,15,17,7,17], ![12,17,14,7,12]] :
        Fin 3 → Fin 5 → ℚ) t e := by
  intro t e
  fin_cases t <;> fin_cases e <;> norm_num [armCost, exampleArm, quintetCode, Fin.sum_univ_succ]

 theorem example_arm_minimum (t : Fin 3) :
    minimum (armCost (fun _ : Unit => exampleArm) () t) =
      if t = 0 then 2 else 7 := by
  apply le_antisymm
  · fin_cases t
    · simpa [example_arm_table] using!
        minimum_le (armCost (fun _ : Unit => exampleArm) () 0) 1
    · simpa [example_arm_table] using!
        minimum_le (armCost (fun _ : Unit => exampleArm) () 1) 3
    · simpa [example_arm_table] using!
        minimum_le (armCost (fun _ : Unit => exampleArm) () 2) 3
  · obtain ⟨e, he⟩ := minimum_attained (armCost (fun _ : Unit => exampleArm) () t)
    rw [← he, example_arm_table]
    fin_cases t <;> fin_cases e <;> norm_num

 theorem example_conditional {ι : Type*} [Fintype ι] (M : ℚ) (t : Fin 3) :
    conditionalBound (fun s => if s = 0 then 0 else M)
      (fun _ : ι => exampleArm) t =
      if t = 0 then 2 * (Fintype.card ι : ℚ) else M + 7 * (Fintype.card ι : ℚ) := by
  have h : ∀ i : ι, minimum (armCost (fun _ : ι => exampleArm) i t) =
      if t = 0 then 2 else 7 := fun _ => example_arm_minimum t
  simp only [conditionalBound, h]
  by_cases ht : t = 0 <;>
    simp [ht, Finset.sum_const, nsmul_eq_mul, mul_comm]

 theorem example_exact {ι : Type*} [Fintype ι] (M : ℚ) (hM : 0 ≤ M) :
    coreBound (fun s => if s = 0 then 0 else M)
      (fun _ : ι => exampleArm) = 2 * (Fintype.card ι : ℚ) := by
  apply le_antisymm
  · have h := minimum_le
      (conditionalBound (fun s => if s = 0 then 0 else M) (fun _ : ι => exampleArm)) 0
    simpa [example_conditional, coreBound] using! h
  · obtain ⟨t, ht⟩ := minimum_attained
      (conditionalBound (fun s => if s = 0 then 0 else M) (fun _ : ι => exampleArm))
    rw [coreBound, ← ht, example_conditional]
    split_ifs
    · exact le_rfl
    · have hm : 0 ≤ (Fintype.card ι : ℚ) := Nat.cast_nonneg _
      linarith

end CoreBounds
