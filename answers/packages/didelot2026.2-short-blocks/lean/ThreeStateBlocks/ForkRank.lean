module

public import ThreeStateBlocks.Blocks

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open scoped Matrix

namespace ThreeStateBlocks

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma differentMeans (z : Params K) (h : z.separated) :
    identifyPair z.p (z.P.mulVec z.p) := by
  have ha := h.1.1
  have hw := h.1.2.2.2.2.1
  have h1w := sub_pos.mpr h.1.2.2.2.2.2
  have hp := sub_pos.mpr h.2.2
  have d1 (he : z.p 0 = z.p 1) : z.P.mulVec z.p 0 ≠ z.P.mulVec z.p 1 := by
    intro hx
    simp [Params.P, fork, Matrix.mulVec, dotProduct, Fin.sum_univ_three, he] at hx
    apply (mul_pos (mul_pos ha h1w) hp).ne'
    linear_combination hx
  have d2 (he : z.p 0 = z.p 2) : z.P.mulVec z.p 0 ≠ z.P.mulVec z.p 2 := by
    intro hx
    simp [Params.P, fork, Matrix.mulVec, dotProduct, Fin.sum_univ_three, he] at hx
    apply (mul_pos (mul_pos ha hw) hp).ne'
    linear_combination -hx
  intro i j he hx
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (d1 he hx)
  · exact False.elim (d2 he hx)
  · exact False.elim (d1 he.symm hx.symm)
  · rfl
  · exact False.elim (h.2.2.ne he)
  · exact False.elim (d2 he.symm hx.symm)
  · exact False.elim (h.2.2.ne he.symm)
  · rfl

/-- `cor:fork` Distinct satellite means suffice even for a coincident centre mean. -/
theorem rankFork (z : Params K) (h : z.separated) :
    (block z.pi z.P z.p).rank = 3 := by
  have ⟨hu,hs,hd⟩ : stochastic z.P ∧ positiveLaw z.pi z.P ∧ balanced z.pi z.P :=
    stationaryFork z.a z.b z.w ⟨h.1.1,h.1.2.1⟩ ⟨h.1.2.2.1,h.1.2.2.2.1⟩ h.1.2.2.2.2
  have hpi (i) := (hs.1 i).ne'
  have hr : reverseChain z.P z.pi = z.P := by
    ext i j
    exact mul_left_cancel₀ (hpi i) ((flip z.P z.pi hpi i j).trans (hd _ _))
  refine rankCriterion _ _ _ hu.2 hpi hs.2.2 ?_ ⟨1,2,h.2.2.ne⟩ (differentMeans z h) ?_
  · rw [forkDet]
    exact mul_ne_zero h.2.1 (positive_beta z h.1).ne'
  · rw [hr]
    exact differentMeans z h

end ThreeStateBlocks
