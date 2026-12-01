module
public import QuartetApprox.TreeWordTemplatePredict
@[expose] public section
namespace QuartetApprox.TreeWordTemplate

def edgeAt (t : Tree Nat) (i : Fin (edgeNames t).length) : Finset Nat := (edgeNames t)[i.val]
def rootIndex (t : Tree Nat) : Fin (edgeNames t).length :=
  ⟨0,by cases t <;> simp [edgeNames]⟩

@[simp] theorem edgeAt_rootIndex (t : Tree Nat) : edgeAt t (rootIndex t)=clade t := by
  cases t <;> rfl

@[simp] theorem edgeAt_mem (t : Tree Nat) (i : Fin (edgeNames t).length) : edgeAt t i∈edgeNames t :=
  List.getElem_mem i.isLt

theorem map_edgeAt (t : Tree Nat) : (List.finRange (edgeNames t).length).map (edgeAt t)=edgeNames t := by
  simpa only [List.finRange,List.map_ofFn,Function.comp_def,edgeAt] using (List.ofFn_getElem (xs := edgeNames t))

theorem reverse_overwrite {A B : Type} (xs : List A) (p : A → Bool) (g : A → B) (fallback : B) :
    xs.reverse.foldl (fun old a => if p a then g a else old) fallback=
      ((xs.find? p).map g).getD fallback := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
      cases h : p a <;> simp [List.find?_cons,h]

def predictedIndex {b : Nat} (anchor : Fin b → Nat) (x : Nat) (t : Tree Nat) (data : Profile) :
    Fin (edgeNames t).length :=
  (List.finRange (edgeNames t).length).reverse.foldl
    (fun old i => if matching anchor x t (edgeAt t i) data then i else old) (rootIndex t)

/-- Reverse scanning with overwrite implements literal first-match
search and its root fallback using only fixed finite edge indices. -/
theorem edgeAt_predictedIndex {b : Nat} (anchor : Fin b → Nat) (x : Nat) (t : Tree Nat) (data : Profile) :
    edgeAt t (predictedIndex anchor x t data)=predictedEdge anchor x t data := by
  unfold predictedIndex
  rw [← List.foldl_hom (edgeAt t) (g₂ := fun old i =>
    if matching anchor x t (edgeAt t i) data then edgeAt t i else old) (by
      intro old i; split <;> rfl)]
  rw [edgeAt_rootIndex,reverse_overwrite]
  unfold predictedEdge
  have hmap := congrArg (fun xs => xs.find? (fun e => matching anchor x t e data)) (map_edgeAt t)
  rw [List.find?_map] at hmap
  simpa only [Function.comp_def] using congrArg (fun o => o.getD (clade t)) hmap

end QuartetApprox.TreeWordTemplate
