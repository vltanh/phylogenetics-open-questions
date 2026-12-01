module
public import StarRefinement.ProjectionCuts
@[expose] public noncomputable section
namespace StarRefinement

theorem finRange_lookup (j : Fin p) : (List.finRange p)[j.val]? = some j := by
  rw [List.getElem?_eq_getElem (by simpa using j.isLt)]
  rw [List.getElem_finRange]
  congr 1

theorem map_finRange_get (L : List β) (len : L.length = p) :
    (List.finRange p).map (fun j => L.get (Fin.cast len.symm j)) = L := by
  apply List.ext_getElem (by simp [len])
  intro j h1 h2
  simp only [List.getElem_map,List.getElem_finRange,List.get_eq_getElem]
  rfl

theorem mapped_index (L : List β) (len : L.length = p) (f : β → γ) (g : Fin p → γ)
    (eq : L.map f = (List.finRange p).map g) (j : Fin p) : f (L.get (Fin.cast len.symm j)) = g j := by
  have getL : L[j.val]? = some (L.get (Fin.cast len.symm j)) := by
    rw [List.getElem?_eq_getElem (by rw [len];exact j.isLt)]
    rfl
  have index := congrArg (fun l => l[j.val]?) eq
  simpa only [List.getElem?_map,getL,finRange_lookup,Option.map_some,Option.some.injEq] using index

theorem finRange_map_inj (f g : Fin p → β) (eq : (List.finRange p).map f = (List.finRange p).map g)
    (j : Fin p) : f j = g j := by
  have index := congrArg (fun l => l[j.val]?) eq
  simpa only [List.getElem?_map,finRange_lookup,Option.map_some,Option.some.injEq] using index

theorem word_empty (A : Aln α k) (i : Fin k) (empty : word A i = []) :
    ∀ q ∈ A, q i = none := List.filterMap_eq_nil_iff.mp empty

theorem blocks_gap (T : Profile α k p) (B : Fin (p+1) → Aln α k)
    (legal : ∀ j, aligns (B j) (T.slots j)) : ∀ j q, q ∈ B j → q T.center = none := by
  intro j
  apply word_empty
  rw [(legal j).2 T.center,T.slots_empty j]

theorem interleave_clean (T : Profile α k p) (B : Fin (p+1) → Aln α k)
    (legal : ∀ j, aligns (B j) (T.slots j)) : clean (interleave B T.anchors) := by
  intro q hq
  rcases List.mem_append.mp hq with hq|hq
  · obtain ⟨j,hj,hq⟩ := List.mem_flatMap.mp hq
    rcases List.mem_append.mp hq with hq|hq
    · exact (legal j.castSucc).1 q hq
    · have eq : q = T.anchors j := List.mem_singleton.mp hq
      rw [eq]
      exact ⟨T.center,T.anchors_live j⟩
  · exact (legal (Fin.last p)).1 q hq

theorem prescribed_isLegal (T : Profile α k p) (i : Fin k) :
    ∀ q ∈ prescribed T i, q.1.isSome || q.2.isSome := by
  intro q hq
  rcases List.mem_append.mp hq with hq|hq
  · obtain ⟨j,hj,hq⟩ := List.mem_flatMap.mp hq
    rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
      rfl
    · have eq := List.mem_singleton.mp hq
      rw [eq]
      simpa using (Or.inl (T.anchors_live j) : (T.anchors j T.center).isSome ∨ (T.anchors j i).isSome)
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    rfl

theorem interleave_compatible (T : Profile α k p) (B : Fin (p+1) → Aln α k)
    (legal : ∀ j, aligns (B j) (T.slots j)) : compatible T (interleave B T.anchors) := by
  refine ⟨interleave_clean T B legal,?_⟩
  intro i
  apply projection_read_injective _ _ (proj_isLegal _ _ _) (prescribed_isLegal T i)
  rw [read_projection,split_interleave T B (blocks_gap T B legal),read_prescribed]
  have words : ∀ j i, word (B j) i = T.slots j i := fun j i => (legal j).2 i
  simp only [coordinateCuts,List.map_map,Function.comp_def,words]

theorem blocks_from_compatible (T : Profile α k p) (A : Aln α k) (legal : compatible T A) :
    ∃ B : Fin (p+1) → Aln α k, (∀ j, aligns (B j) (T.slots j)) ∧ interleave B T.anchors = A := by
  let S := splitBy (fun q => (q T.center).isSome) A
  have readEq (i : Fin k) : coordinateCuts T.center i S =
      ⟨(List.finRange p).map (fun j => (T.slots j.castSucc i,(T.anchors j T.center,T.anchors j i))),
        T.slots (Fin.last p) i⟩ := by
    rw [← read_projection,legal.2 i,read_prescribed]
  have plen : S.parts.length = p := by
    have eq := congrArg (fun R => R.parts.length) (readEq T.center)
    simpa only [coordinateCuts,List.length_map,List.length_finRange] using eq
  let B : Fin (p+1) → Aln α k := Fin.lastCases S.tail (fun j => (S.parts.get (Fin.cast plen.symm j)).1)
  have blast : B (Fin.last p) = S.tail := by simp [B]
  have bcast (j : Fin p) : B j.castSucc = (S.parts.get (Fin.cast plen.symm j)).1 := by simp [B]
  have index (i : Fin k) (j : Fin p) :
      (word (S.parts.get (Fin.cast plen.symm j)).1 i,
        ((S.parts.get (Fin.cast plen.symm j)).2 T.center,(S.parts.get (Fin.cast plen.symm j)).2 i)) =
      (T.slots j.castSucc i,(T.anchors j T.center,T.anchors j i)) := by
    exact mapped_index S.parts plen _ _ (congrArg RowCuts.parts (readEq i)) j
  have anchor (j : Fin p) : (S.parts.get (Fin.cast plen.symm j)).2 = T.anchors j := by
    funext i
    exact congrArg (fun t => t.2.2) (index i j)
  have reconstruct : assemble S = A := assemble_splitBy _ A
  have blockClean (j : Fin p) : clean (S.parts.get (Fin.cast plen.symm j)).1 := by
    intro q hq
    apply legal.1 q
    rw [← reconstruct]
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨S.parts.get (Fin.cast plen.symm j),List.get_mem _ _,List.mem_append_left _ hq⟩
  have tailClean : clean S.tail := by
    intro q hq
    apply legal.1 q
    rw [← reconstruct]
    exact List.mem_append_right _ hq
  have slots : ∀ j, aligns (B j) (T.slots j) := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [blast]
      exact ⟨tailClean,fun i => congrArg RowCuts.tail (readEq i)⟩
    · rw [bcast]
      exact ⟨blockClean j,fun i => congrArg Prod.fst (index i j)⟩
  refine ⟨B,slots,?_⟩
  have parts : S.parts = (List.finRange p).map (fun j => (B j.castSucc,T.anchors j)) := by
    conv_lhs => rw [← map_finRange_get S.parts plen]
    apply List.map_congr_left
    intro j hj
    exact Prod.ext (bcast j).symm (anchor j)
  rw [← reconstruct]
  dsimp only [assemble]
  rw [parts]
  simp only [List.flatMap_map,Function.comp_apply]
  simp only [interleave,blast]

/-- Manuscript theorem `blocks`, in the original concrete alignment model. -/
theorem block_bijection_core (T : Profile α k p) (A : Aln α k) :
    compatible T A ↔ ∃! B : Fin (p+1) → Aln α k,
      (∀ j, aligns (B j) (T.slots j)) ∧ interleave B T.anchors = A := by
  constructor
  · intro legal
    obtain ⟨B,blocks,assembleEq⟩ := blocks_from_compatible T A legal
    refine ⟨B,⟨blocks,assembleEq⟩,?_⟩
    rintro C ⟨cblocks,ceq⟩
    have bcut := split_interleave T B (blocks_gap T B blocks)
    have ccut := split_interleave T C (blocks_gap T C cblocks)
    rw [assembleEq] at bcut
    rw [ceq] at ccut
    have eq := ccut.symm.trans bcut
    have parts := congrArg Cuts.parts eq
    have tail := congrArg Cuts.tail eq
    funext j
    exact Fin.lastCases tail (fun j => congrArg Prod.fst (finRange_map_inj _ _ parts j)) j
  · rintro ⟨B,⟨blocks,assembleEq⟩,unique⟩
    rw [← assembleEq]
    exact interleave_compatible T B blocks

end StarRefinement
