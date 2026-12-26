module
public import QuartetApprox.TreeWordTemplate
@[expose] public section
namespace QuartetApprox.TreeWordTemplate

def anchorLabel {b : Nat} (anchor : Fin b → Nat) (i : Nat) : Nat :=
  if hi : i<b then anchor ⟨i,hi⟩ else 0
def extendedLabel {b : Nat} (anchor : Fin b → Nat) (x i : Nat) : Nat :=
  if hi : i<b then anchor ⟨i,hi⟩ else x
@[simp] theorem anchorLabel_at {b : Nat} (anchor : Fin b → Nat) (i : Fin b) :
    anchorLabel anchor i.val=anchor i := by simp [anchorLabel,i.isLt]
@[simp] theorem extendedLabel_at {b : Nat} (anchor : Fin b → Nat) (x : Nat) (i : Fin b) :
    extendedLabel anchor x i.val=anchor i := by simp [extendedLabel,i.isLt]
@[simp] theorem extendedLabel_extra {b : Nat} (anchor : Fin b → Nat) (x : Nat) :
    extendedLabel anchor x b=x := by simp [extendedLabel]

theorem extended_faithful {b : Nat} (anchor : Fin b → Nat) (injective : Function.Injective anchor)
    (x : Nat) (fresh : ∀ i,x≠anchor i) : FaithfulOn (Finset.range (b+1)) (extendedLabel anchor x) := by
  intro i hi j hj
  have hib : i<b+1 := Finset.mem_range.mp hi
  have hjb : j<b+1 := Finset.mem_range.mp hj
  constructor
  · intro he
    by_cases hi : i<b <;> by_cases hj : j<b
    · have h : anchor ⟨i,hi⟩=anchor ⟨j,hj⟩ := by simpa only [extendedLabel,dite_eq_left hi,dite_eq_left hj] using he
      exact congrArg (fun q : Fin b => q.val) (injective h)
    · have h : anchor ⟨i,hi⟩=x := by simpa only [extendedLabel,dite_eq_left hi,dite_eq_right hj] using he
      exact False.elim (fresh ⟨i,hi⟩ h.symm)
    · have h : x=anchor ⟨j,hj⟩ := by simpa only [extendedLabel,dite_eq_right hi,dite_eq_left hj] using he
      exact False.elim (fresh ⟨j,hj⟩ h)
    · omega
  · rintro rfl; rfl

theorem extended_rename {b : Nat} (anchor : Fin b → Nat) (x : Nat) (t : Tree Nat)
    (bound : clade t⊆Finset.range b) : rename (extendedLabel anchor x) t=rename (anchorLabel anchor) t := by
  apply substitute_congr_on_labels
  intro y hy
  have hb : y<b := Finset.mem_range.mp (bound ((mem_clade y t).mpr hy))
  simp [extendedLabel,anchorLabel,hb]

theorem extended_image {b : Nat} (anchor : Fin b → Nat) (x : Nat) (e : Finset Nat)
    (bound : e⊆Finset.range b) : e.image (extendedLabel anchor x)=e.image (anchorLabel anchor) := by
  apply Finset.image_congr
  intro y hy
  have hb : y<b := Finset.mem_range.mp (bound hy)
  simp [extendedLabel,anchorLabel,hb]

def indices (b : Nat) (i j : Fin b) (whereX : Fin 3) : List Nat :=
  ![[b,i.val,j.val],[i.val,b,j.val],[i.val,j.val,b]] whereX
def expected {b : Nat} (t : Tree Nat) (e : Finset Nat) (i j : Fin b) (whereX : Fin 3) : Fin 3 :=
  tag (graftAt e b t) (indices b i j whereX)

/-- Expected triplet values depend only on the fixed template, edge,
anchor pair and one of three insertion positions. -/
theorem expected_tag_position {b : Nat} (anchor : Fin b → Nat) (injective : Function.Injective anchor)
    (x : Nat) (fresh : ∀ i,x≠anchor i) (t : Tree Nat) (valid : onLabels b t)
    (e : Finset Nat) (he : e∈edgeNames t) (i j : Fin b) (whereX : Fin 3) :
    tag (graftAt (e.image (anchorLabel anchor)) x (rename (anchorLabel anchor) t))
      (TreeWordPredictOrder.query whereX x (anchor i) (anchor j))=expected t e i j whereX := by
  let G := Finset.range (b+1)
  have boundT : clade t⊆Finset.range b := by rw [clade_onLabels b t valid]
  have boundE : e⊆Finset.range b := (edgeName_subset t e he).trans boundT
  have wider : Finset.range b⊆G := Finset.range_subset_range.mpr (by omega)
  have faithful := extended_faithful anchor injective x fresh
  have hExtra : b∈G := by simp [G]
  have hi : i.val∈G := wider (Finset.mem_range.mpr i.isLt)
  have hj : j.val∈G := wider (Finset.mem_range.mpr j.isLt)
  have htag (a c d : Nat) (ha : a∈G) (hc : c∈G) (hd : d∈G) :
      tag (graftAt (e.image (anchorLabel anchor)) x (rename (anchorLabel anchor) t))
        ([a,c,d].map (extendedLabel anchor x))=tag (graftAt e b t) [a,c,d] := by
    have h := graft_tag G (extendedLabel anchor x) faithful e (boundE.trans wider) b a c d
      hExtra ha hc hd t (boundT.trans wider)
    simpa only [extended_image anchor x e boundE,extended_rename anchor x t boundT,extendedLabel_extra] using h
  fin_cases whereX
  · simpa [expected,indices,TreeWordPredictOrder.query,TreeWordPredictOrder.values] using htag b i.val j.val hExtra hi hj
  · simpa [expected,indices,TreeWordPredictOrder.query,TreeWordPredictOrder.values] using htag i.val b j.val hi hExtra hj
  · simpa [expected,indices,TreeWordPredictOrder.query,TreeWordPredictOrder.values] using htag i.val j.val b hi hj hExtra

/-- The finite table gives the original predictor's exact grafted-tree
tag on the very same mergeSort query that its literal lookup reads. -/
theorem expected_tag_sorted {b : Nat} (anchor : Fin b → Nat) (injective : Function.Injective anchor)
    (x : Nat) (fresh : ∀ i,x≠anchor i) (t : Tree Nat) (valid : onLabels b t)
    (e : Finset Nat) (he : e∈edgeNames t) (i j : Fin b) (ordered : anchor i<anchor j) :
    tag (graftAt (e.image (anchorLabel anchor)) x (rename (anchorLabel anchor) t))
      ([x,anchor i,anchor j].mergeSort (·≤·))=
      expected t e i j (TreeWordPredictOrder.position x (anchor i) (anchor j)) := by
  rw [← TreeWordPredictOrder.query_eq_sort x (anchor i) (anchor j) ordered (fresh i) (fresh j)]
  exact expected_tag_position anchor injective x fresh t valid e he i j _

end QuartetApprox.TreeWordTemplate
