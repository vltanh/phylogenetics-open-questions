import EuclideanRepulsion.Defs

set_option autoImplicit false

namespace EuclideanRepulsion

theorem pruning_formula (t : Edges) (b₁ b₂ b₃ b₄ : Bool) :
    pruning t b₁ b₂ b₃ b₄ = siteProb t b₁ b₂ b₃ b₄ := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
    simp [pruning, transition, siteProb, spin, Fintype.sum_bool] <;> ring

theorem mixture_formula (r s u : ℝ) (b₁ b₂ b₃ b₄ : Bool) :
    (siteProb ⟨r,s,r,s,u⟩ b₁ b₂ b₃ b₄ +
      siteProb ⟨s,r,s,r,u⟩ b₁ b₂ b₃ b₄)/2 =
    dataProb (A r s) (B r s u) (C r s u) ((A r s)^2) b₁ b₂ b₃ b₄ := by
  simp only [siteProb, dataProb, A, B, C]
  ring

theorem parseval (x y z D : ℝ) (t : Edges) :
    16 * siteLoss x y z D t = loss x y z D t := by
  simp [siteLoss, siteProb, dataProb, loss, pairLoss, spin, Fintype.sum_bool]
  ring

theorem uniform_realizes (x y z D v w : ℝ) (hv : 0 < v) :
    loss x y z D (uniformEdges v w) = uniformLoss x y z D v w := by
  have hs : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
  have he : v * (w/v) = w := by
    field_simp [ne_of_gt hv]
  have hp : v * Real.sqrt v * Real.sqrt v = v^2 := by
    rw [mul_assoc, hs]
    ring
  simp only [loss, uniformEdges, pairLoss, uniformLoss, hs, he, hp]
  ring

theorem uniform_legal (v w : ℝ) (hv : 0 < v) (hv1 : v ≤ 1)
    (hw : 0 ≤ w) (hwv : w ≤ v) :
    Legal (uniformEdges v w) := by
  have hs0 := Real.sqrt_nonneg v
  have hs1 : Real.sqrt v ≤ 1 := Real.sqrt_le_one.mpr hv1
  have he0 : 0 ≤ w/v := div_nonneg hw hv.le
  have he1 : w/v ≤ 1 := (div_le_one hv).mpr hwv
  exact ⟨hs0, hs1, hs0, hs1, hs0, hs1, hs0, hs1, he0, he1⟩

end EuclideanRepulsion
