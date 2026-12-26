module
public import OrderlySplits.Classify
public import OrderlySplits.Triples
public import OrderlySplits.Restriction
public import OrderlySplits.Walsh
public import OrderlySplits.Witness
public import OrderlySplits.Balanced

public section
namespace OrderlySplits
open scoped Classical
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem full_classification (F : System α) (hb : basis F) : orderly F ↔ circular F := by
  rcases le_or_gt (Fintype.card α) 4 with h|h
  · refine ⟨fun o => ?_,hb.orderly_of_circular⟩
    exact (orderly_triples F hb.1 hb.2.1 o).mpr (no_four hb o h)
  exact classification_large F hb h

end OrderlySplits
