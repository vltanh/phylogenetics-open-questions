module

public import Bicomb.Offspring

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {a b c x : Labels} {t u h : Hierarchy} {p : Law} {W : GroupElimination.Weights}

/-- The normalized weight at a vertex, evaluated on the restricted tree beneath it. -/
def kernelVertex (W : GroupElimination.Weights) (x : Labels) (h : Hierarchy) : ℝ :=
  if x.card = 1 then 1 else
  (∑ a ∈ h, if x \ a ∈ h then GroupElimination.split W a.card (x \ a).card else 0) / 2

private theorem kernelVertex_fork (W : GroupElimination.Weights)
    (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b) :
    kernelVertex W (a ∪ b) (fork a b t u) = GroupElimination.split W a.card b.card := by
  have hn : (a ∪ b).card ≠ 1 := by rw [root_card ht hu hd]; omega
  have hne : a ≠ b := by
    intro e
    obtain ⟨i, hi⟩ := Shape.tips ht
    exact Finset.disjoint_left.mp hd hi (e ▸ hi)
  rw [kernelVertex, ite_eq_right hn, ← Finset.sum_filter, complementary_fork ht hu hd,
    Finset.sum_pair hne, Finset.union_sdiff_cancel_left hd, Finset.union_sdiff_cancel_right hd,
    GroupElimination.split_flip W b.card a.card]
  ring

/-- Multiply the normalized split weights over the vertices of the hierarchy. -/
def kernelLaw (W : GroupElimination.Weights) (x : Labels) (h : Hierarchy) : ℝ :=
  if Binary x h then ∏ c ∈ h, kernelVertex W c (restrictTree h c) else 0

theorem kernel_grounded (W : GroupElimination.Weights) : Grounded (kernelLaw W) := by
  constructor
  · intro i
    simp [kernelLaw, Binary.leaf, kernelVertex]
  · intro x h hn
    simp [kernelLaw, hn]

theorem kernel_realizes (W : GroupElimination.Weights) : Kernel (kernelLaw W) W := by
  intro a b t u ht hu hd
  have left :
      (∏ c ∈ t, kernelVertex W c (restrictTree (fork a b t u) c)) =
      ∏ c ∈ t, kernelVertex W c (restrictTree t c) := by
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [Shape.restrict_left ht hu hd (Growth.below ht hc) (cluster_nonempty ht hc)]
  have right :
      (∏ c ∈ u, kernelVertex W c (restrictTree (fork a b t u) c)) =
      ∏ c ∈ u, kernelVertex W c (restrictTree u c) := by
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [Shape.fork_comm, Shape.restrict_left hu ht hd.symm (Growth.below hu hc)
      (cluster_nonempty hu hc)]
  simp only [kernelLaw, ite_eq_left (Binary.node ht hu hd), ite_eq_left ht, ite_eq_left hu]
  conv_lhs => arg 1; rw [fork]
  rw [Finset.prod_insert (root_notMem_children ht hu hd), restrict_binary_self (Binary.node ht hu hd),
    kernelVertex_fork W ht hu hd, Finset.prod_union (child_disjoint ht hu hd), left, right, mul_assoc]

theorem kernel_realization_unique (W : GroupElimination.Weights) :
    ∃! p, Grounded p ∧ Kernel p W := by
  refine ⟨kernelLaw W, ⟨kernel_grounded W, kernel_realizes W⟩, ?_⟩
  rintro p ⟨hg,hk⟩
  funext x h
  by_cases hb : Binary x h
  · induction hb with
    | leaf i => rw [hg.1, (kernel_grounded W).1]
    | node ht hu hd ih₁ ih₂ => rw [hk ht hu hd, kernel_realizes W ht hu hd, ih₁, ih₂]
  · rw [hg.2 x h hb, (kernel_grounded W).2 x h hb]

theorem kernel_exists (W : GroupElimination.Weights) : ∃ p, Grounded p ∧ Kernel p W :=
  (kernel_realization_unique W).exists

theorem kernel_nonneg (hg : Grounded p) (hk : Kernel p W) (hb : Binary x h) :
    0 ≤ p x h := by
  induction hb with
  | leaf i => rw [hg.1 i]; exact zero_le_one
  | node ht hu hd ih₁ ih₂ =>
    rw [hk ht hu hd]
    exact mul_nonneg (mul_nonneg (GroupElimination.split_nonneg _ _ _) ih₁) ih₂

end Bicomb
