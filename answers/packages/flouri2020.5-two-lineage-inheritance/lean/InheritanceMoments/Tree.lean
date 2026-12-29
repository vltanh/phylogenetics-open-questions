module

public import InheritanceMoments.TreeDefs
public import InheritanceMoments.Profiles
public import InheritanceMoments.Epoch

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

theorem tree_eigen {J : Type*} [Fintype J] [DecidableEq J] (g : ModeTree J)
    (x : J → DNA) :
    treeMoment g x = Real.exp (-(treeCost g)) * pattern (cladeMode g) x := by
  induction g generalizing x with
  | tip k => simp [treeMoment, treeCost, cladeMode]
  | arc t a ih =>
    rw [treeMoment, treeCost, cladeMode, neg_add, Real.exp_add]
    simp_rw [ih, mul_left_comm _ (Real.exp (-(treeCost a))), ← Finset.mul_sum]
    rw [block_eigen, neg_mul]
    ring
  | fork a b ia ib =>
    simp only [treeMoment]
    rw [ia, ib, mul_mul_mul_comm, block_product, treeCost, neg_add, Real.exp_add]
    rfl

theorem tree_character {J : Type*} [Fintype J] [DecidableEq J] (g : ModeTree J) :
    (∑ x, treeMoment g x) / 4 ^ Fintype.card J =
      if ∀ i, cladeMode g i = neutral then Real.exp (-(treeCost g)) else 0 := by
  simp_rw [tree_eigen]
  rw [← Finset.mul_sum, mul_div_assoc, root_character]
  split <;> simp

/-- The target population has j other lineages. The unchanged part z
includes all hazard rates in other populations and the mutation loss
of all unaffected lineages. -/
theorem merger_loss {J : Type*} [Fintype J] (a b : J → DNA) (j : ℕ)
    (z : ℝ) {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    r * (j+1 : ℝ) * j / 2 + z + d * activeSites (fun i => combine (a i) (b i)) <
      r * (j+2 : ℝ) * (j+1) / 2 + z + d * (activeSites a + activeSites b) := by
  have h := one_merge_drop (mul_pos hr (show (0:ℝ) < j+1 by positivity))
    (mul_le_mul_of_nonneg_left (block_loss a b) hd)
    (z := r * (j+1 : ℝ) * j / 2 + z)
  linarith

end

end InheritanceMoments
