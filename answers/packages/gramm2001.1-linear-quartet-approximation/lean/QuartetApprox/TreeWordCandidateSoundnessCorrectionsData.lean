module
public import QuartetApprox.TreeWordClassesLeaf
public import QuartetApprox.TreeWordCorrectionModel
public import QuartetApprox.TreeWordLocalFamily
@[expose] public section
namespace QuartetApprox.TreeWordCandidateSoundness.Corrections
open TreeWordTemplate TreeWordClassData TreeWordLocalCollection

/-- Total interpretation of numeric edge IDs. Out-of-range IDs use the
same actual root clade as the source predictor's fallback. -/
def decodedEdge {b : Nat} (anchor : Fin b → Nat) (T : Tree Nat) (id : Nat) : Finset Nat :=
  if h : id<(edgeNames T).length then actualEdge anchor T ⟨id,h⟩
  else actualEdge anchor T (rootIndex T)

@[simp] theorem decodedEdge_val {b : Nat} (anchor : Fin b → Nat) (T : Tree Nat)
    (i : Fin (edgeNames T).length) : decodedEdge anchor T i.val=actualEdge anchor T i := by
  simp only [decodedEdge,i.isLt,dite_eq_left,Fin.eta]

/-- At a single queried leaf, changing the base elsewhere cannot change
head-priority corrections at that leaf. -/
theorem patch_base_at (base other : Nat → Finset Nat) (edits : List PlacementEdit) (x : Nat)
    (same : base x=other x) : patchPlacement base edits x=patchPlacement other edits x := by
  induction edits with
  | nil => exact same
  | cons edit edits ih =>
    by_cases hit : x=edit.1 <;> simp [patchPlacement,Function.update,hit,ih]

theorem decoded_prediction {b : Nat} (anchor : Fin b → Nat) (ordered : StrictMono anchor)
    (T : Tree Nat) (valid : onLabels b T) (data : Profile) (x : Nat)
    (fresh : ∀ i,x≠anchor i) :
    decodedEdge anchor T (predictedIndex anchor x T data).val=
      predict data (rename (anchorLabel anchor) T) x := by
  rw [decodedEdge_val]
  unfold actualEdge
  rw [edgeAt_predictedIndex]
  exact (predictedEdge_correct anchor ordered x fresh T valid data).symm

/-- The literal numeric controller implements the original source
correction model at every fresh leaf, including repeated edit locations. -/
theorem placement_patch {b : Nat} (anchor : Fin b → Nat) (ordered : StrictMono anchor)
    (T : Tree Nat) (valid : onLabels b T) (data : Profile)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames T).length)
    (x : Nat) (fresh : ∀ i,x≠anchor i) :
    placement anchor T (TreeWordClasses.indexFunction anchor T data edits bounded) x=
      patchPlacement (predict data (rename (anchorLabel anchor) T))
        (edits.map (fun edit => (edit.1,decodedEdge anchor T edit.2))) x := by
  let base : Nat → Nat := fun y => (predictedIndex anchor y T data).val
  have result := TreeWordCorrection.patchPlacement_result (decodedEdge anchor T) base edits x
  have changed := patch_base_at (fun y => decodedEdge anchor T (base y))
    (predict data (rename (anchorLabel anchor) T))
    (edits.map (fun edit => (edit.1,decodedEdge anchor T edit.2))) x
    (decoded_prediction anchor ordered T valid data x fresh)
  have ht : TreeWordCorrection.result x (base x) edits<(edgeNames T).length :=
    TreeWordCorrection.result_lt x (base x) _ edits (predictedIndex anchor x T data).isLt bounded
  change actualEdge anchor T ⟨TreeWordCorrection.result x (base x) edits,ht⟩=_
  rw [← decodedEdge_val anchor T ⟨_,ht⟩]
  exact result.symm.trans changed

theorem fresh_of_extra {b : Nat} (n : Nat) (anchor : Fin b → Nat) (T : Tree Nat)
    (valid : onLabels b T) (x : Nat) (hx : x∈extra n anchor T) : ∀ i,x≠anchor i := by
  intro i same
  have absent := (Finset.mem_sdiff.mp hx).2
  apply absent
  rw [same]
  exact anchor_in_clade anchor T valid i

theorem placement_patch_extra {b : Nat} (n : Nat) (anchor : Fin b → Nat) (ordered : StrictMono anchor)
    (T : Tree Nat) (valid : onLabels b T) (data : Profile)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames T).length)
    (x : Nat) (hx : x∈extra n anchor T) :
    placement anchor T (TreeWordClasses.indexFunction anchor T data edits bounded) x=
      patchPlacement (predict data (rename (anchorLabel anchor) T))
        (edits.map (fun edit => (edit.1,decodedEdge anchor T edit.2))) x :=
  placement_patch anchor ordered T valid data edits bounded x (fresh_of_extra n anchor T valid x hx)

end QuartetApprox.TreeWordCandidateSoundness.Corrections
