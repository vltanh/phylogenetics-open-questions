module

public import OutgroupRestriction.ExampleDefs

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestrictionProof
open OutgroupRestriction Finset

/-- `prop:loss`. Pruning the leaf 7 and suppressing its unary parent gives
the displayed trinet in each full input. -/
theorem restriction_witness :
    Binary lossInput {1,7,8,9} ∧ Binary treeInput {1,7,8,9} ∧
    reduceAt (removeVertex lossInput 7) 3 = withTwoReticulations ∧
    reduceAt (removeVertex treeInput 7) 3 = afterCollapse := by
  decide

/-- `thm:exists`. Binary rooted realizations for the examples with all
leaves below reticulations. -/
theorem no_source_examples :
    Increasing pairedBlobs ∧ Binary pairedBlobs {7,8,13,14} ∧
    reticulations pairedBlobs = {5,6,11,12} ∧ PendantRetics pairedBlobs {7,8,13,14} ∧
    Increasing simpleBlob ∧ Binary simpleBlob {8,9,10} ∧
    reticulations simpleBlob = {5,6,7} ∧ PendantRetics simpleBlob {8,9,10} := by
  decide

/-- `prop:sharp`. The bottom labels have distinct reticulation parents. -/
theorem reversal_binary (b : Bool) :
    Increasing (reversal b) ∧ Binary (reversal b) flipLabels ∧
    reticulations (reversal b) = {7,8,9} := by
  cases b <;> decide

/-- `prop:sharp`. A root- and label-preserving map cannot even preserve
undirected adjacency from the first reversal to the second. -/
theorem reversal_distinct (f : ℕ → ℕ) (hr : f 0 = 0) (hb : f 10 = 10)
    (edges : PreservesAdj (reversal false) (reversal true) f) : False := by
  have a := edges 0 3 (by left; decide)
  have b := edges 3 7 (by left; decide)
  have c := edges 7 10 (by left; decide)
  simp [Adj,reversal,hr,hb] at a c
  rcases a with l|l <;> simp [Adj,reversal,l,c] at b

/-- `prop:sharp`. The outgroup itself fixes the root neighbour. -/
theorem marked_distinct (f : ℕ → ℕ) (ho : f 13 = 13) (hb : f 10 = 10)
    (edges : PreservesAdj (markedFlip false) (markedFlip true) f) : False := by
  have r := edges 0 13 (by left; decide)
  have a := edges 0 3 (by left; decide)
  have b := edges 3 7 (by left; decide)
  have c := edges 7 10 (by left; decide)
  simp [Adj,markedFlip,reversal,ho] at r
  simp [Adj,markedFlip,reversal,r,hb] at a c
  rcases a with l|l|l <;> simp [Adj,markedFlip,reversal,l,c] at b

/-- `prop:sharp`. The exhibited bijections agree on the labels and carry
every ordinary trinet arc set to its counterpart. -/
theorem reversal_cards (x : ℕ) (hx : x ∈ flipLabels) :
    flipMap x 0 = 0 ∧ (∀ y ∈ flipLabels, flipMap x y = y) ∧
    relabel (flipMap x) (flipCard false x) = flipCard true x := by
  simp [flipLabels] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> decide

/-- `prop:sharp`. Deleting the outgroup gives identical directed and
undirected edge sets once the root is suppressed. -/
theorem unmarked_card :
    omitMark false = omitMark true := by
  decide

end OutgroupRestrictionProof
