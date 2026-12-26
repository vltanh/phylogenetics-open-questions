module
public import QuartetApprox.TreeWordCandidateSoundnessCorrectionsData
@[expose] public section
namespace QuartetApprox.TreeWordCandidateSoundness.Corrections
open TreeWordTemplate TreeWordClassData TreeWordLocalCollection

/-- Each native correction list has an exact numeric-ID encoding; the
proof chooses IDs only as a completeness witness for the concrete loops. -/
theorem encode_edits {b : Nat} (anchor : Fin b → Nat) (T : Tree Nat)
    (allowed : Finset Nat) (edits : List PlacementEdit)
    (cover : ∀ edit∈edits,edit.1∈allowed ∧ edit.2∈edgeNames (rename (anchorLabel anchor) T)) :
    ∃ numeric : List (Nat×Nat),numeric.length=edits.length ∧
      (∀ edit∈numeric,edit.1∈allowed ∧ edit.2<(edgeNames T).length) ∧
      numeric.map (fun edit => (edit.1,decodedEdge anchor T edit.2))=edits := by
  induction edits with
  | nil => exact ⟨[],rfl,by simp,rfl⟩
  | cons edit edits ih =>
    have head := cover edit (List.mem_cons_self)
    obtain ⟨i,hi⟩ := actualEdge_exists anchor T edit.2 head.2
    obtain ⟨numeric,len,bounded,decoded⟩ := ih (fun edit he => cover edit (List.mem_cons_of_mem _ he))
    refine ⟨(edit.1,i.val)::numeric,by simp only [List.length_cons,len],?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨head.1,i.isLt⟩
      · exact bounded q hq
    · simp only [List.map_cons,decoded,decodedEdge_val,hi,Prod.mk.eta]

/-- The original source's bounded correction enumeration is included in
bounded numeric label/edge tuples, preserving list order and head priority. -/
theorem encode_correctionEdits {b : Nat} (n R : Nat) (anchor : Fin b → Nat) (T : Tree Nat)
    (edits : List PlacementEdit)
    (member : edits∈correctionEdits (extra n anchor T) (edgeNames (rename (anchorLabel anchor) T)) R) :
    ∃ numeric : List (Nat×Nat),numeric.length=edits.length ∧ numeric.length≤R ∧
      (∀ edit∈numeric,edit.1<n ∧ edit.2<(edgeNames T).length) ∧
      numeric.map (fun edit => (edit.1,decodedEdge anchor T edit.2))=edits := by
  obtain ⟨length,cover⟩ := (mem_correctionEdits _ _ _ _).mp member
  obtain ⟨numeric,len,bounded,decoded⟩ := encode_edits anchor T (extra n anchor T) edits cover
  refine ⟨numeric,len,len.le.trans length,?_,decoded⟩
  intro edit he
  have h := bounded edit he
  exact ⟨Finset.mem_range.mp (Finset.mem_sdiff.mp h.1).1,h.2⟩

/-- Transfer the source good branch to the literal corrected-index
placement used by the class-array machine, with no predictor replacement. -/
theorem numeric_witness {b : Nat} (n R : Nat) (anchor : Fin b → Nat) (ordered : StrictMono anchor)
    (T : Tree Nat) (valid : onLabels b T) (data : Profile) (target : Nat → Finset Nat)
    (edits : List PlacementEdit)
    (member : edits∈correctionEdits (extra n anchor T) (edgeNames (rename (anchorLabel anchor) T)) R)
    (correct : ∀ x∈extra n anchor T,
      patchPlacement (predict data (rename (anchorLabel anchor) T)) edits x=target x) :
    ∃ numeric : List (Nat×Nat),numeric.length=edits.length ∧ numeric.length≤R ∧
      ∃ bounded : ∀ edit∈numeric,edit.2<(edgeNames T).length,
        (∀ edit∈numeric,edit.1<n) ∧
        numeric.map (fun edit => (edit.1,decodedEdge anchor T edit.2))=edits ∧
        ∀ x∈extra n anchor T,
          placement anchor T (TreeWordClasses.indexFunction anchor T data numeric bounded) x=target x := by
  obtain ⟨numeric,len,length,bounds,decoded⟩ := encode_correctionEdits n R anchor T edits member
  let bounded : ∀ edit∈numeric,edit.2<(edgeNames T).length := fun edit he => (bounds edit he).2
  refine ⟨numeric,len,length,bounded,(fun edit he => (bounds edit he).1),decoded,?_⟩
  intro x hx
  rw [placement_patch_extra n anchor ordered T valid data numeric bounded x hx,decoded]
  exact correct x hx

end QuartetApprox.TreeWordCandidateSoundness.Corrections
