module
public import LevelTwoWern.Counting
public import LevelTwoWern.Theta
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter
open scoped Classical

open Relation

lemma blob_mem {N : Network} {a y : ℕ} (h : y ∈ Blob N a) :
    y ∈ N.vertices.erase N.root ∧ ReflTransGen (InCycle N) a y :=
  mem_filter.mp h

lemma inCycle_adj {N : Network} {x y : ℕ} (h : InCycle N x y) :
    UAdj N x y ∧ ∃ l, Cycle N l ∧ x ∈ l ∧ y ∈ l := by
  obtain ⟨l,h⟩ := h
  refine ⟨?_,x::y::l,h,by simp,by simp⟩
  obtain ⟨a,r,eq,_,_,hc⟩ := h
  exact (List.isChain_cons_cons.mp hc).1

lemma blob_no_leaf {N : Network} (v : Valid N) {a : ℕ}
    (large : 1 < (Blob N a).card) {x : ℕ} (hx : x ∈ Blob N a) : x ∉ N.leaves := by
  have endpoint {u w : ℕ} (e : InCycle N u w) : u ∉ N.leaves ∧ w ∉ N.leaves := by
    obtain ⟨_,l,h,hu,hw⟩ := inCycle_adj e
    have none (i : ℕ) (hi : i ∈ l) (hl : i ∈ N.leaves) : False := by
      obtain ⟨b,_,c,_,ne,p,q⟩ := Theta.thick_cycle h i (List.mem_toFinset.mpr hi)
      exact ne (leaf_single v hl p q)
    exact ⟨none u hu,none w hw⟩
  by_cases eq : x = a
  · subst x
    obtain ⟨y,hy,ne⟩ := exists_mem_ne large a
    have path := (blob_mem hy).2
    rcases path.cases_head with rfl|⟨z,h,_⟩
    · exact (ne rfl).elim
    · exact (endpoint h).1
  · rcases (blob_mem hx).2.cases_tail with rfl|⟨z,_,h⟩
    · exact (eq rfl).elim
    · exact (endpoint h).2

lemma tree_edge {N : Network} {B : Finset ℕ} {x y : ℕ}
    (p : Within B (BackboneAdj N) x y) :
    (x,y) ∈ TreeEdges N B ∨ (y,x) ∈ TreeEdges N B := by
  have e := p.2.2
  rcases lt_or_gt_of_ne e.2.2.1 with h|h
  · exact .inl (mem_filter.mpr ⟨mem_product.mpr ⟨p.1,p.2.1⟩,h,e⟩)
  · refine .inr (mem_filter.mpr ⟨mem_product.mpr ⟨p.2.1,p.1⟩,h,
      e.2.1,e.1,e.2.2.1.symm,?_⟩)
    exact e.2.2.2.elim (fun r => .inr (.inl r)) fun r =>
      r.elim Or.inl (fun q => .inr (.inr q.symm))

lemma tree_count (N : Network) (B : Finset ℕ) (a : ℕ) (ha : a ∈ B)
    (conn : ∀ y ∈ B, ReflTransGen (Within B (BackboneAdj N)) a y) :
    B.card ≤ (TreeEdges N B).card + 1 := by
  let E := TreeEdges N B
  let selected (D : Finset ℕ) := E.filter fun e => e.1 ∈ D ∧ e.2 ∈ D
  have enough (D : Finset ℕ) (ad : a ∈ D) (db : D ⊆ B)
      (hs : D.card ≤ (selected D).card + 1) :
      B.card ≤ E.card + 1 := by
    generalize hn : B.card - D.card = n
    induction n using Nat.strong_induction_on generalizing D with
    | ind n ih =>
      by_cases eq : D = B
      · subst D
        exact hs.trans (Nat.add_le_add_right (card_le_card (filter_subset _ _)) _)
      obtain ⟨y,hy,ny⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨db,eq⟩)
      have cut : ∃ x ∈ D, ∃ z ∈ B, z ∉ D ∧ Within B (BackboneAdj N) x z := by
        have path := conn y hy
        clear hy
        induction path with
        | refl => contradiction
        | @tail u w _ e step =>
          by_cases hu : u ∈ D
          · exact ⟨u,hu,w,e.2.1,ny,e⟩
          · exact step hu
      obtain ⟨x,hx,z,hz,nz,e⟩ := cut
      have inc : selected D ⊂ selected (insert z D) := by
        constructor
        · intro p hp
          obtain ⟨m,u,w⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨m,mem_insert_of_mem u,mem_insert_of_mem w⟩
        · intro sub
          rcases tree_edge e with h|h
          · exact nz (mem_filter.mp (sub (mem_filter.mpr
              ⟨h,mem_insert_of_mem hx,mem_insert_self _ _⟩))).2.2
          · exact nz (mem_filter.mp (sub (mem_filter.mpr
              ⟨h,mem_insert_self _ _,mem_insert_of_mem hx⟩))).2.1
      have hg := card_lt_card inc
      have hd := card_insert_of_notMem nz
      have sub := insert_subset hz db
      have lt := card_le_card sub
      exact ih (B.card - (insert z D).card) (by omega) _ (mem_insert_of_mem ad) sub
        (by omega) rfl
  apply enough {a} (by simp) (singleton_subset_iff.mpr ha)
  simp

end LevelTwoWern
