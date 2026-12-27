module

public import SevenNode.Model

@[expose] public section

namespace SevenNode

open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem finite_columns (shape : Shape) :
    (∀ i j : Index shape, column shape i = column shape j → i = j) ∧
    ((univ : Finset (Index shape)).image (column shape) =
      (univ : Finset State).image (rawColumn shape)) := by
  cases shape <;> decide

theorem column_table (shape : Shape) :
    Function.Injective (column shape) ∧
      Set.range (column shape) = Set.range (rawColumn shape) := by
  refine ⟨fun _ _ => (finite_columns shape).1 _ _, ?_⟩
  have h := congrArg (fun s : Finset Grade => (s : Set Grade)) (finite_columns shape).2
  simpa only [coe_image, coe_univ, Set.image_univ] using h

end SevenNode
