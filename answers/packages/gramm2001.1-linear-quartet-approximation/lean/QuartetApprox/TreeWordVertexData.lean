module
public import QuartetApprox.TreeWordVertexFrame
@[expose] public section
namespace QuartetApprox.TreeWordVertexData
open TreeWordRelabel (unary)

def selected (n : Nat) (classes : List (Fin 3)) :=
  (List.range n).filter (fun x => decide (classes.getD x 2=0))
def vertices (n : Nat) (classes : List (Fin 3)) := 0::(selected n classes).map Nat.succ
def emits (classes : List (Fin 3)) (x : Nat) := TreeWordVertexBody.emits (classes.getD x 2) x

theorem vertices_nodup (n : Nat) (classes : List (Fin 3)) : (vertices n classes).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨by simp,?_⟩
  exact (List.nodup_range.filter _).map Nat.succ_injective

theorem vertices_sorted (n : Nat) (classes : List (Fin 3)) : (vertices n classes).Pairwise (·≤·) := by
  apply List.pairwise_cons.mpr
  refine ⟨by intro a ha; omega,?_⟩
  rw [List.pairwise_map]
  have hs : (selected n classes).Pairwise (·≤·) := List.Pairwise.sublist List.filter_sublist List.pairwise_le_range
  exact hs.imp (by intro a b hab; omega)

theorem class_zero (G : Finset Nat) (below : Tree Nat) (x : Nat) :
    TreeWordRouteStream.leafClass G below x=0 ↔ x∈G := by
  by_cases hx : x∈G
  · simp [TreeWordRouteStream.leafClass,hx]
  · simp only [TreeWordRouteStream.leafClass,ite_eq_right hx]
    split_ifs <;> simp [hx]

theorem selected_mem (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (n : Nat) (sub : extra⊆Finset.range n) (x : Nat) :
    x∈selected n (TreeWordRouteData.classes B extra loc e n) ↔ x∈placementGroup extra loc e := by
  have hclass (hx : x<n) : (TreeWordRouteData.classes B extra loc e n).getD x 2=
      TreeWordRouteStream.leafClass (placementGroup extra loc e)
        (edgeBelow (sortedReference (placementGroup extra loc)) B e) x := by
    rw [List.getD_eq_getElem _ _ (by simpa only [TreeWordRouteData.classes_length] using hx)]
    exact TreeWordRouteData.class_get B extra loc e he n x hx
  simp only [selected,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨hx,hc⟩
    rw [hclass hx] at hc
    exact (class_zero _ _ x).mp hc
  · intro hx
    have hn : x<n := Finset.mem_range.mp (sub (Finset.mem_filter.mp hx).1)
    exact ⟨hn,by rw [hclass hn]; exact (class_zero _ _ x).mpr hx⟩

/-- Increasing label order produces precisely the existing canonical
sorted optionCode vertex list, with the marker0 first. -/
theorem vertices_eq (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (n : Nat) (sub : extra⊆Finset.range n) :
    vertices n (TreeWordRouteData.classes B extra loc e n)=TreeWordLocalInput.vertices extra loc e := by
  have hp : (vertices n (TreeWordRouteData.classes B extra loc e n)).Perm (TreeWordLocalInput.vertices extra loc e) := by
    apply (List.perm_ext_iff_of_nodup (vertices_nodup _ _) (TreeWordLocalInput.vertices_nodup _ _ _)).mpr
    intro x
    simp [vertices,selected_mem B extra loc e he n sub,TreeWordLocalInput.vertices,localDomain,
      Finset.image_image,optionCode,placementGroup]
  exact hp.eq_of_pairwise' (vertices_sorted _ _) (TreeWordLocalInput.vertices_sorted _ _ _)

theorem selected_bytes (xs : List Nat) (classes : List (Fin 3)) :
    xs.flatMap (emits classes)=encodeWords
      ((xs.filter (fun x => decide (classes.getD x 2=0))).map (fun x => unary (x+1))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : classes.getD x 2=0 <;>
      simp only [List.flatMap_cons,emits,TreeWordVertexBody.emits,hx,ite_true,ite_false,
        List.filter_cons,decide_true,decide_false,eq_self,Bool.false_eq_true,
        List.map_cons,encodeWords_cons,ih,List.nil_append]

theorem vertices_bytes (n : Nat) (classes : List (Fin 3)) :
    ((List.range n).flatMap (emits classes)).reverse++[false]=
      (encodeWords ((vertices n classes).map unary)).reverse := by
  rw [selected_bytes]
  simp only [vertices,List.map_cons,encodeWords_cons,List.reverse_append,selected,List.map_map,
    Function.comp_apply,Nat.succ_eq_add_one,TreeWordRelabel.unary_zero,encodeWord_nil,
    List.reverse_cons,List.reverse_nil,List.nil_append]
  rfl

end QuartetApprox.TreeWordVertexData
