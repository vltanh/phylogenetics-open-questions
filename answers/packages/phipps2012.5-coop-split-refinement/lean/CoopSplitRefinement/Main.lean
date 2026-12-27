module

public import CoopSplitRefinement.Arbitrary
public import CoopSplitRefinement.Criterion
public import CoopSplitRefinement.Drawing
public import CoopSplitRefinement.Partition
public import CoopSplitRefinement.Repetition

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

/-- `thm:negative` A permitted run has no subdivision meeting the split cut condition. -/
theorem Proof.counterexample :
    Cut.history Cut.network ∧ A2.coop Cut.network 16 12 ∧
    (∃ orders, ValidOrders Cut.network orders) ∧
    ∀ base : ℕ, 28 ≤ base →
      ¬∃ orders, ValidOrders Cut.network orders ∧
        A2.access (refined Cut.network base orders) 2 16 12 := by
  obtain ⟨a, b, p, q, t, s, r⟩ := Proof.cascade
  obtain ⟨d, e, f⟩ := Proof.pruning
  obtain ⟨l, c⟩ := Proof.leaf_network
  refine ⟨⟨l, a, b, t, s, r, p, q, d, e, f, Proof.perimeter⟩, c, ?_, ?_⟩
  · have ne : ∀ e ∈ Cut.network, e.labels.Nonempty := by decide +kernel
    refine ⟨fun j => (Cut.network.get j).labels.toList, ?_⟩
    intro j
    exact ⟨nodup_toList _, toList_toFinset _,
      fun h => (ne _ (Cut.network.get_mem j)).ne_empty (toList_eq_nil.mp h)⟩
  · rintro base hb ⟨orders,ho,h⟩
    obtain ⟨hv,bad⟩ := (Proof.cut_failure base hb orders ho).2 14 (by simp)
    obtain ⟨i,p⟩ := h 14 hv
    have impossible := bad (16+i.val) (by omega) p
    omega

end

end CoopSplitRefinement
