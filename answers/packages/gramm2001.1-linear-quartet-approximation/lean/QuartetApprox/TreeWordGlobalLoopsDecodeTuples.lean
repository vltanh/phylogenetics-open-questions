module
public import QuartetApprox.TreeWordGlobalLoopsDecodeRegisters
@[expose] public section
namespace QuartetApprox.TreeWordGlobal.Loops
open WordProgram TreeWordEnumerate
open TreeWordCandidateSoundness.Corrections

theorem bounds_eq (b r n E : Nat) :
    bounds b r n E=List.replicate (b+r) n++List.replicate r E := by
  apply List.ext_getElem
  · simp only [bounds,List.length_ofFn,List.length_append,List.length_replicate]; omega
  · intro i hi hj
    simp only [bounds,List.getElem_ofFn,List.getElem_append,List.length_replicate,List.getElem_replicate]
    by_cases hit : i<b+r <;> simp [hit]

def sourceTuple {b : Nat} (anchor : Fin b → Nat) (edits : List (Nat×Nat)) : List Nat :=
  List.ofFn anchor++(edits.map Prod.fst++edits.map Prod.snd)

@[simp] theorem sourceTuple_length {b : Nat} (anchor : Fin b → Nat) (edits : List (Nat×Nat)) :
    (sourceTuple anchor edits).length=b+2*edits.length := by
  simp only [sourceTuple,List.length_append,List.length_ofFn,List.length_map]; omega

theorem sourceTuple_mem {b : Nat} (anchor : Fin b → Nat) (edits : List (Nat×Nat)) (n E : Nat)
    (anchorBound : ∀ i,anchor i<n) (editBound : ∀ edit∈edits,edit.1<n ∧ edit.2<E) :
    sourceTuple anchor edits∈tuples (bounds b edits.length n E) := by
  have anchors : Bounded (List.ofFn anchor) (List.replicate b n) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp,?_⟩
    intro i hi hj
    have hib : i<b := by simpa only [List.length_ofFn] using hi
    simpa only [List.get_eq_getElem,List.getElem_ofFn,List.getElem_replicate] using anchorBound ⟨i,hib⟩
  have corrections := (mem_tuples _ _).mp (separateTuple_mem n E edits editBound)
  have packet := List.rel_append anchors corrections
  apply (mem_tuples _ _).mpr
  simpa only [Bounded,sourceTuple,bounds_eq,List.replicate_add,List.append_assoc] using packet

theorem tupleAnchors_sourceTuple {b : Nat} (anchor : Fin b → Nat) (edits : List (Nat×Nat)) :
    tupleAnchors b (sourceTuple anchor edits)=anchor := by
  funext i
  unfold tupleAnchors
  rw [getD_at _ i.val (by rw [sourceTuple_length]; have hi := i.isLt; omega)]
  change (List.ofFn anchor++(edits.map Prod.fst++edits.map Prod.snd))[i.val]=_
  rw [List.getElem_append_left (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn,Fin.eta]

theorem tupleEdits_sourceTuple {b : Nat} (anchor : Fin b → Nat) (edits : List (Nat×Nat)) :
    tupleEdits b edits.length (sourceTuple anchor edits)=edits := by
  have first : ((sourceTuple anchor edits).drop b).take edits.length=edits.map Prod.fst := by
    have dropped : (sourceTuple anchor edits).drop b=edits.map Prod.fst++edits.map Prod.snd := by
      simpa only [sourceTuple,List.length_ofFn] using
        (List.drop_left (l₁ := List.ofFn anchor) (l₂ := edits.map Prod.fst++edits.map Prod.snd))
    rw [dropped]
    simpa only [List.length_map] using (List.take_left (l₁ := edits.map Prod.fst) (l₂ := edits.map Prod.snd))
  have second : ((sourceTuple anchor edits).drop (b+edits.length)).take edits.length=edits.map Prod.snd := by
    change (((List.ofFn anchor)++(edits.map Prod.fst++edits.map Prod.snd)).drop (b+edits.length)).take edits.length=_
    rw [← List.append_assoc]
    have off : (List.ofFn anchor++edits.map Prod.fst).length=b+edits.length := by simp
    rw [← off,List.drop_left]
    exact List.take_of_length_le (by simp)
  rw [tupleEdits_eq_zip _ _ _ (sourceTuple_length anchor edits),first,second]
  clear first second
  induction edits with
  | nil => rfl
  | cons edit edits ih => simp only [List.map_cons,List.zip_cons_cons,ih,Prod.mk.eta]

theorem sourceTuple_complete {b : Nat} (anchor : Fin b → Nat) (edits : List (Nat×Nat)) (n E : Nat)
    (anchorBound : ∀ i,anchor i<n) (editBound : ∀ edit∈edits,edit.1<n ∧ edit.2<E) :
    sourceTuple anchor edits∈tuples (bounds b edits.length n E) ∧
      tupleAnchors b (sourceTuple anchor edits)=anchor ∧
      tupleEdits b edits.length (sourceTuple anchor edits)=edits :=
  ⟨sourceTuple_mem anchor edits n E anchorBound editBound,tupleAnchors_sourceTuple anchor edits,
    tupleEdits_sourceTuple anchor edits⟩

end QuartetApprox.TreeWordGlobal.Loops
