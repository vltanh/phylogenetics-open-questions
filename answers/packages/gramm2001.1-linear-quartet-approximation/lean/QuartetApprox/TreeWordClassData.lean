module
public import QuartetApprox.TreeWordTemplateBelow
public import QuartetApprox.TreeWordRouteData
public import QuartetApprox.TreeWordCorrection
@[expose] public section
namespace QuartetApprox.TreeWordClassData
open TreeWordTemplate
open TreeWordRouteStream (lowerEdges computedLeafClass)

def extra {b : Nat} (n : Nat) (anchor : Fin b → Nat) (t : Tree Nat) : Finset Nat :=
  Finset.range n\clade (rename (anchorLabel anchor) t)
def placement {b : Nat} (anchor : Fin b → Nat) (t : Tree Nat)
    (index : Nat → Fin (edgeNames t).length) (x : Nat) : Finset Nat :=
  (edgeAt t (index x)).image (anchorLabel anchor)
def anchorClass (e : Finset Nat) (i : Nat) : Fin 3 := if i∈e then 1 else 2
def extraClass (t : Tree Nat) (e : Finset Nat) (i : Fin (edgeNames t).length) : Fin 3 :=
  if edgeAt t i=e then 0 else if edgeAt t i∈lowerEdges t e then 1 else 2
def anchorEdits {b : Nat} (anchor : Fin b → Nat) (e : Finset Nat) : List (Nat×Nat) :=
  (List.finRange b).map (fun i => (anchor i,(anchorClass e i.val).val))

theorem anchor_mem_image {b : Nat} (anchor : Fin b → Nat) (hi : Function.Injective anchor)
    (e : Finset Nat) (he : e⊆Finset.range b) (i : Fin b) :
    anchor i∈e.image (anchorLabel anchor) ↔ i.val∈e := by
  constructor
  · intro h
    obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp h
    have hjb : j<b := Finset.mem_range.mp (he hj)
    have hij : (⟨j,hjb⟩ : Fin b)=i := hi (by simpa [anchorLabel,hjb] using heq)
    simpa only [← hij] using hj
  · intro h; exact Finset.mem_image.mpr ⟨i.val,h,anchorLabel_at anchor i⟩

theorem anchor_in_clade {b : Nat} (anchor : Fin b → Nat) (t : Tree Nat)
    (valid : onLabels b t) (i : Fin b) : anchor i∈clade (rename (anchorLabel anchor) t) := by
  rw [mem_clade]
  apply (actual_labels anchor t valid).mem_iff.mpr
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem anchor_computed {b : Nat} (anchor : Fin b → Nat) (hi : Function.Injective anchor)
    (t : Tree Nat) (valid : onLabels b t) (e : Finset Nat) (he : e∈edgeNames t)
    (index : Nat → Fin (edgeNames t).length) (n : Nat) (i : Fin b) :
    computedLeafClass (rename (anchorLabel anchor) t) (extra n anchor t) (placement anchor t index)
      (e.image (anchorLabel anchor)) (anchor i)=anchorClass e i.val := by
  have hnot : anchor i∉extra n anchor t := by
    intro h
    exact (Finset.mem_sdiff.mp h).2 (anchor_in_clade anchor t valid i)
  have heG := (edgeName_subset t e he).trans (by rw [clade_onLabels b t valid])
  simp only [computedLeafClass,hnot,false_and,ite_false,or_false,
    anchor_mem_image anchor hi e heG i,anchorClass]

theorem fresh_in_extra {b : Nat} (anchor : Fin b → Nat) (t : Tree Nat) (valid : onLabels b t)
    (n x : Nat) (hx : x<n) (fresh : ∀ i,x≠anchor i) : x∈extra n anchor t := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hx,?_⟩
  intro hc
  have hm := (actual_labels anchor t valid).mem_iff.mp ((mem_clade x _).mp hc)
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
  exact fresh i hi.symm

theorem extra_computed {b : Nat} (anchor : Fin b → Nat) (hi : Function.Injective anchor)
    (t : Tree Nat) (valid : onLabels b t) (e : Finset Nat) (he : e∈edgeNames t)
    (index : Nat → Fin (edgeNames t).length) (n x : Nat) (hx : x<n) (fresh : ∀ i,x≠anchor i) :
    computedLeafClass (rename (anchorLabel anchor) t) (extra n anchor t) (placement anchor t index)
      (e.image (anchorLabel anchor)) x=extraClass t e (index x) := by
  have hG : clade t⊆Finset.range b := by rw [clade_onLabels b t valid]
  have heG := (edgeName_subset t e he).trans hG
  have hqG := (edgeName_subset t (edgeAt t (index x)) (edgeAt_mem t (index x))).trans hG
  have hxExtra := fresh_in_extra anchor t valid n x hx fresh
  have hxEdge : x∉e.image (anchorLabel anchor) := by
    rintro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    have hjb : j<b := Finset.mem_range.mp (heG hj)
    exact fresh ⟨j,hjb⟩ (by simp [anchorLabel,hjb])
  have heq := image_eq_iff (Finset.range b) (anchorLabel anchor) (anchor_faithful anchor hi)
    (edgeAt t (index x)) e hqG heG
  have hbelow := image_mem_lowerEdges_iff (Finset.range b) (anchorLabel anchor) (anchor_faithful anchor hi)
    t hG e (edgeAt t (index x)) heG hqG
  simp only [computedLeafClass,hxExtra,true_and,hxEdge,false_or,placement,heq,hbelow,extraClass]

theorem anchor_result_fresh {b : Nat} (anchor : Fin b → Nat) (e : Finset Nat) (x : Nat)
    (fresh : ∀ i,x≠anchor i) : TreeWordCorrection.result x 3 (anchorEdits anchor e)=3 := by
  suffices ∀ xs : List (Fin b),TreeWordCorrection.result x 3
      (xs.map (fun i => (anchor i,(anchorClass e i.val).val)))=3 by exact this _
  intro xs
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,TreeWordCorrection.result_cons,fresh i,ite_false,ih]

theorem anchor_result_at {b : Nat} (anchor : Fin b → Nat) (hi : Function.Injective anchor)
    (e : Finset Nat) (i : Fin b) :
    TreeWordCorrection.result (anchor i) 3 (anchorEdits anchor e)=(anchorClass e i.val).val := by
  suffices ∀ xs : List (Fin b),i∈xs → TreeWordCorrection.result (anchor i) 3
      (xs.map (fun j => (anchor j,(anchorClass e j.val).val)))=(anchorClass e i.val).val by
    exact this _ (List.mem_finRange i)
  intro xs
  induction xs with
  | nil => simp
  | cons j xs ih =>
    intro hm
    by_cases hij : i=j
    · subst j; simp
    · have hv : anchor i≠anchor j := hi.ne hij
      have ht : i∈xs := (List.mem_cons.mp hm).resolve_left hij
      simpa only [List.map_cons,TreeWordCorrection.result_cons,hv,ite_false] using ih ht

end QuartetApprox.TreeWordClassData
