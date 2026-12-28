module
public import ShiftSP.Sample
@[expose] public noncomputable section
namespace ShiftSP
open Finset
open scoped Classical

variable {I J X : Type} [Fintype I] [Fintype J]

variable [LinearOrder I] (D : Code X J) (K : ℝ) (h : Valid D K)

omit [Fintype J] in
theorem flipSum (x y : I → X) :
    ∑ i, past D x i (y i) = ∑ i, future D y i (x i) := by
  unfold past future
  rw [sum_comm]

theorem radSymm (x y : X) : rad D x y = rad D y x := by
  unfold rad sq
  apply sum_congr rfl
  intro i _
  ring

include h in
theorem anchor [Nonempty I] (y : I → X) :
    ∃ j, (Fintype.card I : ℝ) * (∑ i, rad D (y i) (y j)) ≤ 8 * score D y := by
  obtain ⟨j,b⟩ := choose (fun j => ∑ i, rad D (y i) (y j))
  refine ⟨j,b.trans ?_⟩
  have e : ∑ j, ∑ i, rad D (y i) (y j) ≤
      ∑ j, 4*(past D y j (y j)+future D y j (y j)) := by
    apply sum_le_sum
    intro i _
    unfold past future
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro j _
    rcases lt_trichotomy j i with l|rfl|g
    · simpa [l,l.not_gt] using h.price (y j) (y i)
    · simp [rad,sq]
    rw [radSymm]
    simpa [g,g.not_gt] using h.price (y i) (y j)
  rw [← mul_sum,sum_add_distrib,flipSum] at e
  unfold score
  linarith

include h in
theorem vectorBudget (a : X) (y : I → X) :
    ∑ j, sq (field D a y j) ≤ (Fintype.card I : ℝ)*K*∑ i, rad D (y i) a := by
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have bound : sq (field D a y j) ≤ ∑ _i : I, sq (D.change a (y j)) := by
    unfold sq
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro k _
    simp only [field]
    split <;> first | exact le_rfl | simpa using sq_nonneg (D.change a (y j) k)
  rw [sum_const, card_univ, nsmul_eq_mul] at bound
  rw [mul_assoc]
  exact bound.trans (mul_le_mul_of_nonneg_left (h.energy a (y j)) (by positivity))

include h in
theorem exactFuture (a : X) (y : I → X) (i : I) (u : X) :
    predict D a (fun z => ∑ j, field D a y j z) i u = future D y i u := by
  unfold predict future
  simp only [mul_sum]
  rw [sum_comm (f := fun k j => D.read u k * field D a y j (i,k)), ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hij : i < j
  · simp [field,hij,h.rep]
  simp [field,hij]

end ShiftSP
