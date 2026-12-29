module

public import AllLevelsAPX.Branch

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {N : Network} {n k p v a c u x : ℕ} {B C D : Finset ℕ}

theorem neighbor {g : Graph} (big : 1 < C.card) (conn : connectedOn g C) (ha : a ∈ C) :
    ∃ b ∈ C, adj g a b := by
  obtain ⟨v,hv,ne⟩ := exists_mem_ne big a
  obtain ⟨b,e,_⟩ := (conn a ha v hv).cases_head.resolve_left (Ne.symm ne)
  exact ⟨b,e.2⟩

theorem neighbor_without {g : Graph} (blob : block g C) (ha : a ∈ C) (hp : p ∈ C) (ne : a ≠ p) :
    ∃ b ∈ C, b ≠ p ∧ adj g a b := by
  have big : 1 < (C.erase p).card := by
    have := card_erase_add_one hp
    have := blob.1
    omega
  obtain ⟨b,h,e⟩ := neighbor big (blob.2.2.2 _ hp) (mem_erase.mpr ⟨ne,ha⟩)
  exact ⟨b,(mem_erase.mp h).2,(mem_erase.mp h).1,e⟩

theorem Core.contains (core : Core N B) (rt : rooted N.toGraph) (hc : block N.toGraph C) :
    C ⊆ B := by
  intro v hv
  by_contra out
  obtain ⟨a,h,best⟩ := (C \ B).exists_max_image (height N.toGraph)
    ⟨v,mem_sdiff.mpr ⟨hv,out⟩⟩
  obtain ⟨ha,na⟩ := mem_sdiff.mp h
  have parent (p : ℕ) (hp : p ∈ C) (e : adj N.toGraph a p) : N.toGraph.rel p a := by
    apply e.resolve_left
    intro arc
    exact (height_step rt arc).not_ge (best _ (mem_sdiff.mpr ⟨hp, fun t =>
      na (core.upstream _ _ arc t)⟩))
  obtain ⟨p,hp,e⟩ := neighbor (by have := hc.1; omega) hc.2.2.1 ha
  have pa := parent _ hp e
  have ne : a ≠ p := fun eq => by have h := height_step rt pa; rw [eq] at h; exact lt_irrefl _ h
  obtain ⟨b,hb,diff,edge⟩ := neighbor_without hc ha hp ne
  exact diff (only_source (core.outside _ (hc.2.1 ha) na) (parent _ hb edge) pa)

theorem Core.maximal (core : Core N B) (rt : rooted N.toGraph) : maximalBlob N B :=
  ⟨core.blob, fun _ h sub => Subset.antisymm (core.contains rt h) sub⟩

theorem Core.excludes_tip (core : Core N B) (valid : Valid N n k) (ha : a < n) :
    N.leaf a ∉ B := by
  intro h
  have incoming (x : ℕ) (e : adj N.toGraph (N.leaf a) x) : N.toGraph.rel x (N.leaf a) := by
    apply e.resolve_left
    intro arc
    have eq := tip_stop valid ha (.single arc)
    have := height_step valid.1 arc
    rw [eq] at this
    exact lt_irrefl _ this
  obtain ⟨p,hp,e⟩ := neighbor (by have := core.blob.1; omega) core.blob.2.2.1 h
  have pa := incoming _ e
  have ne : N.leaf a ≠ p := fun eq => by
    have := height_step valid.1 pa; rw [eq] at this; exact lt_irrefl _ this
  obtain ⟨b,_,diff,edge⟩ := neighbor_without core.blob h hp ne
  have nonroot : N.leaf a ≠ N.root := by
    intro eq
    have tip := (label_tip valid ha).2
    rw [eq,valid.1.2.2.1] at tip; contradiction
  have deg : N.toGraph.indeg (N.leaf a) = 1 := by
    rcases valid.2.2.2.2.2.2 _ (label_tip valid ha).1 nonroot with h|h
    · exact h.1
    · exact False.elim (by have := h.2; rw [(label_tip valid ha).2] at this; contradiction)
  exact diff (only_source deg (incoming _ edge) pa)

namespace Bud

variable (w : Bud N n k p)

def extended (B : Finset ℕ) := if p ∈ B then insert w.b B else B

theorem extends_set : B ⊆ w.extended B := by
  unfold extended; split
  · exact subset_insert _ _
  · exact Subset.refl _

theorem b_mem (hp : p ∈ B) : w.b ∈ w.extended B := by
  simp [extended, hp]

theorem old_mem (ha : a ∈ N.V) : a ∈ w.extended B ↔ a ∈ B := by
  unfold extended; split <;> simp [(w.nb ha).symm]

theorem up_ne : w.u ≠ p := by
  intro eq
  have := height_step w.rt w.edge
  rw [eq] at this; exact lt_irrefl _ this

theorem connected (conn : connectedOn N.toGraph D)
    (sub : D ⊆ C) (incl : C ⊆ insert w.b D)
    (can : w.u ∈ D → p ∈ D → w.b ∈ C) (back : w.b ∈ C → w.u ∈ D ∨ p ∈ D) :
    connectedOn w.grow.toGraph C := by
  have step (a c : ℕ) (ha : a ∈ D) (hc : c ∈ D) (e : N.toGraph.rel a c) :
      joined w.grow.toGraph C a c := by
    by_cases eq : (a,c) = (w.u,p)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have hb := can ha hc
      exact .head ⟨sub ha,hb,Or.inl w.ub⟩ (.single ⟨hb,sub hc,Or.inl w.bp⟩)
    · exact .single ⟨sub ha,sub hc,Or.inl (w.keep e eq)⟩
  have preserve {a c : ℕ} (path : joined N.toGraph D a c) : joined w.grow.toGraph C a c := by
    induction path with
    | refl => exact .refl
    | tail _ e ih =>
      rcases e with ⟨ha,hc,arc|arc⟩
      · exact ih.trans (step _ _ ha hc arc)
      · exact ih.trans (step _ _ hc ha arc).reverse
  have access (v : ℕ) (h : v ∈ C) : ∃ u ∈ D, joined w.grow.toGraph C v u := by
    rcases mem_insert.mp (incl h) with rfl|hv
    · rcases back h with hu|hp
      · exact ⟨_,hu,.single ⟨h,sub hu,Or.inr w.ub⟩⟩
      · exact ⟨_,hp,.single ⟨h,sub hp,Or.inl w.bp⟩⟩
    · exact ⟨v,hv,.refl⟩
  intro a ha c hc
  obtain ⟨u,hu,au⟩ := access _ ha
  obtain ⟨v,hv,cv⟩ := access _ hc
  exact au.trans ((preserve (conn _ hu _ hv)).trans cv.reverse)

theorem without_new (core : Core N B) (hp : p ∈ B) : connectedOn w.grow.toGraph B := by
  have hu := core.upstream _ _ w.edge hp
  have no : w.b ∉ B := fun h => w.branch (core.blob.2.1 h)
  have conn : connectedOn w.grow.toGraph (B.erase w.u) :=
    w.connected (core.blob.2.2.2 _ hu) (Subset.refl _) (subset_insert ..)
      (fun h => False.elim (notMem_erase _ _ h)) (fun h => False.elim (no (mem_of_mem_erase h)))
  apply attach_connected conn (erase_subset ..)
  intro a ha
  by_cases eq : a = w.u
  · subst a
    obtain ⟨v,hv,ne,edge⟩ := neighbor_without core.blob hu hp w.up_ne
    have diff : v ≠ w.u := fun eq => by
      subst v
      have loop : N.toGraph.rel w.u w.u := edge.elim id id
      exact lt_irrefl _ (height_step w.rt loop)
    refine ⟨v,mem_erase.mpr ⟨diff,hv⟩,.single ⟨hu,hv,?_⟩⟩
    rcases edge with e|e
    · exact Or.inl (w.keep e (fun e => ne (Prod.mk.inj e).2))
    · exact Or.inr (w.keep e (fun e => diff (Prod.mk.inj e).1))
  · exact ⟨a,mem_erase.mpr ⟨eq,ha⟩,.refl⟩

theorem blob (core : Core N B) : block w.grow.toGraph (w.extended B) := by
  have sub := w.extends_set (B := B)
  have incl : w.extended B ⊆ insert w.b B := by
    unfold extended; split
    · exact Subset.refl _
    · exact subset_insert ..
  refine ⟨core.blob.1.trans (card_le_card sub),incl.trans (insert_subset
    (mem_insert_self ..) (fun _ h => w.old (core.blob.2.1 h))),?_,?_⟩
  · exact w.connected core.blob.2.2.1 sub incl (fun _ hp => w.b_mem hp)
      (by
        intro hb
        right
        by_contra no
        rw [extended, ite_eq_right no] at hb
        exact w.branch (core.blob.2.1 hb))
  · intro v hv
    rcases mem_insert.mp (incl hv) with rfl|h
    · have hp : p ∈ B := by
        by_contra no
        have : w.b ∈ B := by simpa [extended,no] using hv
        exact w.branch (core.blob.2.1 this)
      rw [extended, ite_eq_left hp, erase_insert (fun g => w.branch (core.blob.2.1 g))]
      exact w.without_new core hp
    · refine w.connected (core.blob.2.2.2 _ h) (erase_subset_erase _ sub) ?_ ?_ ?_
      · intro x hx
        obtain ⟨ne,hx⟩ := mem_erase.mp hx
        exact (mem_insert.mp (incl hx)).elim (fun eq => mem_insert.mpr (Or.inl eq))
          (fun e => mem_insert_of_mem (mem_erase.mpr ⟨ne,e⟩))
      · intro _ hp
        exact mem_erase.mpr ⟨w.nb (core.blob.2.1 h),w.b_mem (mem_of_mem_erase hp)⟩
      · intro hb
        have hp : p ∈ B := by
          by_contra no
          have : w.b ∈ B := by simpa [extended,no] using (mem_of_mem_erase hb)
          exact w.branch (core.blob.2.1 this)
        by_cases eq : p = v
        · exact Or.inl (mem_erase.mpr ⟨eq ▸ w.up_ne,core.upstream _ _ w.edge hp⟩)
        · exact Or.inr (mem_erase.mpr ⟨eq,hp⟩)

end Bud

end AllLevelsAPX
