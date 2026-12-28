module
public import LevelTwoWern.Connected
public import LevelTwoWern.Moore
public import LevelTwoWern.Replace
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter
open scoped Classical

open Relation

lemma blob_connected (N : Network) (v : Valid N) (s : SimpleSuppression N)
    (a : ℕ) (ha : a ∈ N.vertices.erase N.root) (y : ℕ) (hy : y ∈ Blob N a) :
    ReflTransGen (Within (Blob N a) (BackboneAdj N)) a y := by
  have ind : ∀ z, ReflTransGen (InCycle N) a z →
      z ∈ Blob N a ∧ ReflTransGen (Within (Blob N a) (BackboneAdj N)) a z := by
    intro z p
    induction p with
    | refl => exact ⟨mem_filter.mpr ⟨ha,.refl⟩,.refl⟩
    | @tail u w p e ih =>
      have adj := (inCycle_adj e).1
      have h : w ∈ Blob N a := mem_filter.mpr ⟨adj.2.1,p.tail e⟩
      refine ⟨h,?_⟩
      rcases (adj_split v _ _).mp adj with t | c
      · exact ih.2.tail ⟨ih.1,h,t⟩
      · exact ih.2.trans (replace_contact N v s a u w ih.1 c).2
  exact (ind y (blob_mem hy).2).2

lemma blob_links (N : Network) (v : Valid N) (s : SimpleSuppression N)
    (a : ℕ) (ha : a ∈ N.vertices.erase N.root) (r : Rank N a ≤ 2) :
    (LinkEdges N (Blob N a)).card ≤ 2 := by
  let B := Blob N a
  have h1 := edge_sum N v s B
  have h2 := tree_count N B a (mem_filter.mpr ⟨ha,.refl⟩) (blob_connected N v s a ha)
  change (Edges N B).card + 1 - B.card ≤ 2 at r
  change (LinkEdges N B).card ≤ 2
  omega

def endpoints (E : Finset Arc) : Finset ℕ := E.image Prod.fst ∪ E.image Prod.snd

lemma endpoints_bound (E : Finset Arc) :
    (endpoints E).card ≤ 2 * E.card := by
  unfold endpoints
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma blob_partition (N : Network) (v : Valid N) (s : SimpleSuppression N)
    (a : ℕ) (hsize : 1 < (Blob N a).card) :
    Blob N a ⊆ Branches N ∪ endpoints (LinkEdges N (Blob N a)) := by
  intro x hx
  have xo := (blob_mem hx).1
  have xv : x ∈ N.vertices.erase N.root \ N.leaves :=
    mem_sdiff.mpr ⟨xo,blob_no_leaf v hsize hx⟩
  have di := v.2.2.2.2.2.2.2.2.2.1 x xv
  apply mem_union.mpr
  rcases di with ⟨⟨⟨i,j⟩,c,hi⟩,_⟩|⟨_,d⟩
  · have aux (y : ℕ) (e : ContactAdj N x y) (ne : x ≠ y) :
        x ∈ endpoints (LinkEdges N (Blob N a)) := by
      have hy := (replace_contact N v s a x y hx e).1
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact mem_union_left _ (mem_image.mpr ⟨(x,y),
          mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,lt,e⟩,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(y,x),
          mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,lt,e.symm⟩,rfl⟩)
    right
    change i = x ∨ j = x at hi
    rcases hi with rfl|rfl
    · exact aux j (.inl c) (vcon v c).2.2
    · exact aux i (.inr c) (vcon v c).2.2.symm
  · exact .inl (mem_filter.mpr ⟨xv,d⟩)

theorem level_two_needs_six (N : Network) (valid : Valid N) (simple : SimpleSuppression N)
    (level : ExactLevelTwo N) (girth : GirthSix N) : 6 ≤ N.leaves.card := by
  obtain ⟨a,ha,r⟩ := level.2
  let B := Blob N a
  change (Edges N B).card + 1 - B.card = 2 at r
  have lo := core_size N B girth (by omega)
  have links := blob_links N valid simple a ha (le_of_eq r)
  have large : 1 < B.card := by omega
  have hb := card_le_card (blob_partition N valid simple a large)
  have h := hb.trans (card_union_le _ _)
  have e := endpoints_bound (LinkEdges N B)
  have c := branch_card N valid
  unfold B at *
  omega

end LevelTwoWern
