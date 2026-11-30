import IntermediateExcess.Basic
import LinearCFI.Main

/-!
This module is intentionally STACKED on PR #466. It reuses that work's
actual uncoloured graph construction and complete leaf-card isomorphisms.
There is no hidden assumption of reconstructibility or of an abstract card
chart: the imported theorem `LinearCFI.every_leaf_count` is its proof.
-/
namespace IntermediateExcess
open LinearCFI

/-- Claimed negative answer to `erdos2019-all.1`, as a corollary of
`LinearCFI.every_leaf_count`. The graphs, isomorphism definitions and card
model are precisely those in the original PR #466, not a new gadget model. -/
theorem intermediate_nonreconstructible (r : ℕ) (hr : 4 ≤ r) :
    ∃ m : ℕ,
      Fintype.card (Label m) = r ∧
      BinaryNetwork (evenCharge m) ∧ BinaryNetwork (oddCharge m) ∧
      ¬ Nonempty (LeafIso (evenCharge m) (oddCharge m)) ∧
      (∀ x : Label m, Nonempty (CardIso (evenCharge m) (oddCharge m) x)) ∧
      (3 < (graph (evenCharge m)).edgeFinset.card - Fintype.card (Vertex m)) ∧
      ((graph (evenCharge m)).edgeFinset.card - Fintype.card (Vertex m) <
        formerThreshold r) := by
  obtain ⟨m, hm, hn0, hn1, hne, hcards, _hv, _he0, _he1,
    _ex0, _ex1⟩ := LinearCFI.every_leaf_count r hr
  refine ⟨m, hm, hn0, hn1, hne, hcards, ?_⟩
  have hsize : m + 4 = r := by
    have hsize0 := LinearCFI.label_count m
    omega
  have hex := LinearCFI.linear_excess (evenCharge m)
  have hwin := strict_excess_window r hr
  change 3 < (graph (evenCharge m)).edgeFinset.card - Fintype.card (Vertex m) ∧
    (graph (evenCharge m)).edgeFinset.card - Fintype.card (Vertex m) <
      formerThreshold r
  rw [hex,hsize]
  exact hwin

end IntermediateExcess
