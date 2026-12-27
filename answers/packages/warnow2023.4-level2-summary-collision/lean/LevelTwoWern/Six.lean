module
public import LevelTwoWern.Lower
public import LevelTwoWern.MakeFrame
public import LevelTwoWern.Degree
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter
open scoped Classical

lemma contact_branch {N : Network} (v : Valid N) {x : ℕ}
    (hx : x ∈ N.vertices.erase N.root \ N.leaves) :
    x ∈ Branches N ∨ ∃ y, ContactAdj N x y := by
  rcases v.2.2.2.2.2.2.2.2.2.1 x hx with ⟨⟨⟨i,j⟩,c,hi⟩,_⟩|⟨_,d⟩
  · change i = x ∨ j = x at hi
    right
    rcases hi with rfl|rfl
    · exact ⟨j,.inl c⟩
    · exact ⟨i,.inr c⟩
  · exact .inl (mem_filter.mpr ⟨hx,d⟩)

lemma blob_six_info (N : Network) (v : Valid N) (s : SimpleSuppression N)
    (g : GirthSix N) (hl : N.leaves.card = 6) (a : ℕ) (ha : a ∈ N.vertices.erase N.root)
    (r : Rank N a = 2) :
    (Blob N a).card = 8 ∧ (Edges N (Blob N a)).card = 9 ∧
      (LinkEdges N (Blob N a)).card = 2 ∧ Branches N ⊆ Blob N a := by
  let B := Blob N a
  change (Edges N B).card + 1 - B.card = 2 at r
  have lo := core_size N B g (by omega)
  have links := blob_links N v s a ha (le_of_eq r)
  have large : 1 < B.card := by omega
  have hb := blob_partition N v s a large
  have h := (card_le_card hb).trans (card_union_le _ _)
  have e := endpoints_bound (LinkEdges N B)
  have c := branch_card N v
  have eq : B = Branches N ∪ endpoints (LinkEdges N B) := by
    apply eq_of_subset_of_card_le hb
    have u := card_union_le (Branches N) (endpoints (LinkEdges N B))
    unfold B at *
    omega
  have sub : Branches N ⊆ B := by rw [eq]; exact subset_union_left
  unfold B at *
  exact ⟨by omega,by omega,by omega,sub⟩

open Relation

lemma around {N : Network} {x z : ℕ} (l t : List ℕ)
    (hc : Cycle N ((x :: l) ++ z :: t)) :
    ReflTransGen (InCycle N) x z := by
  induction l generalizing t x with
  | nil => exact .single ⟨t,hc⟩
  | cons y l ih =>
    refine ReflTransGen.head (b := y) ⟨l ++ z :: t,hc⟩ (ih (t ++ [x]) ?_)
    have rot : Cycle N (((y :: l) ++ z :: t) ++ [x]) := Replacement.rotate_cycle hc
    rwa [List.append_assoc] at rot

lemma reverse_cycle {N : Network} {x y : ℕ} (p : ReflTransGen (InCycle N) x y) :
    ReflTransGen (InCycle N) y x := by
  induction p with
  | refl => exact .refl
  | @tail a b _ e ih =>
    obtain ⟨t,h⟩ := e
    exact (around t [] (Replacement.rotate_cycle h)).trans ih

lemma blob_large {N : Network} (g : GirthSix N) {x y : ℕ}
    (hx : x ∈ N.vertices.erase N.root) (ne : x ≠ y) (hy : y ∈ Blob N x) :
    6 ≤ (Blob N x).card := by
  rcases (blob_mem hy).2.cases_head with rfl | ⟨z,⟨t,h⟩,_⟩
  · contradiction
  let l := x :: z :: t
  have sub : l.toFinset ⊆ Blob N x := by
    intro w hw
    have mem := List.mem_toFinset.mp hw
    have path : ReflTransGen (InCycle N) x w := by
      rcases List.mem_cons.mp mem with rfl | hit
      · exact .refl
      obtain ⟨a,b,e⟩ := List.mem_iff_append.mp hit
      exact around a b (by simpa only [List.cons_append,e] using h)
    refine mem_filter.mpr ⟨?_,path⟩
    rcases path.cases_tail with rfl | ⟨u,_,e⟩
    · exact hx
    · exact (inCycle_adj e).1.2.1
  have nd : l.Nodup := by
    obtain ⟨_,_,_,_,nd,_⟩ := h
    exact nd
  exact (g l h).trans ((List.toFinset_card_of_nodup nd).symm.le.trans (card_le_card sub))

lemma contact_in_blob {N : Network} (v : Valid N) (s : SimpleSuppression N)
    (g : GirthSix N) (hl : N.leaves.card = 6) (level : ExactLevelTwo N)
    {a : ℕ} (ha : a ∈ N.vertices.erase N.root)
    (r : Rank N a = 2) {x y : ℕ} (h : ContactAdj N x y) : x ∈ Blob N a := by
  have allB := (blob_six_info N v s g hl a ha r).2.2.2
  have adj := (adj_split v _ _).mpr (.inr h)
  have inx : x ∈ Blob N x := mem_filter.mpr ⟨adj.1,.refl⟩
  have card := blob_large g adj.1 adj.2.2.1 (replace_contact N v s x x y inx h).1
  by_contra out
  have sub : Blob N x ⊆ endpoints (LinkEdges N (Blob N x)) := by
    intro z hz
    rcases mem_union.mp (blob_partition N v s x (by omega) hz) with b|e
    · exact (out (mem_filter.mpr ⟨adj.1,
        (blob_mem (allB b)).2.trans (reverse_cycle (blob_mem hz).2)⟩)).elim
    · exact e
  have up := (card_le_card sub).trans (endpoints_bound _)
  have links := blob_links N v s x adj.1 (level.1 x adj.1)
  omega


lemma six_frame (N : Network) (v : Valid N) (s : SimpleSuppression N)
    (g : GirthSix N) (hl : N.leaves.card = 6) (level : ExactLevelTwo N) :
    Nonempty (Frame N) ∧ N.contacts.card = 2 := by
  obtain ⟨a,ha,r⟩ := level.2
  let B := Blob N a
  obtain ⟨size,edges,links,branches⟩ := blob_six_info N v s g hl a ha r
  have contain {x y : ℕ} (h : ContactAdj N x y) : x ∈ B :=
    contact_in_blob v s g hl level ha r h
  have eq : B = N.vertices.erase N.root \ N.leaves := by
    ext x
    constructor
    · intro hx
      exact mem_sdiff.mpr ⟨(blob_mem hx).1,blob_no_leaf v (by omega) hx⟩
    · intro hx
      rcases contact_branch v hx with h|⟨w,h⟩
      · exact branches h
      · exact contain h
  obtain ⟨F,_⟩ := make_frame N v s g B eq size edges hl
  refine ⟨⟨F⟩,?_⟩
  rw [← links]
  let orient := fun e : Arc => if e.1 < e.2 then e else e.swap
  apply card_bij (fun e _ => orient e)
  · rintro ⟨x,y⟩ h
    have c : ContactAdj N x y := .inl h
    rcases lt_or_gt_of_ne (vcon v h).2.2 with l|l
    · simpa only [orient,ite_eq_left l] using
        (show (x,y) ∈ LinkEdges N B from
          mem_filter.mpr ⟨mem_product.mpr ⟨contain c,contain c.symm⟩,l,c⟩)
    · simpa only [orient,ite_eq_right (not_lt.mpr l.le),Prod.swap_prod_mk] using
        (show (y,x) ∈ LinkEdges N B from
          mem_filter.mpr ⟨mem_product.mpr ⟨contain c.symm,contain c⟩,l,c.symm⟩)
  · intro e he f hf eq'
    have inc (u : Arc) : Incident u (orient u).1 := by
      unfold orient
      split
      · exact .inl rfl
      · exact .inr rfl
    by_contra ne
    exact v.2.2.2.2.1 e he f hf ne ⟨(orient e).1,inc e,by rw [eq']; exact inc f⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨_,l,c⟩ := mem_filter.mp h
    change x < y at l
    rcases c with h|h
    · exact ⟨(x,y),h,ite_eq_left l⟩
    · exact ⟨(y,x),h,ite_eq_right (not_lt.mpr l.le)⟩

end LevelTwoWern
