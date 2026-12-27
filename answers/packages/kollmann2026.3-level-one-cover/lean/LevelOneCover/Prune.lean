module

public import LevelOneCover.Sequence

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M P Q : Network} {A : Finset Arc} {Y : Finset ℕ} {x y z : ℕ}

lemma Clean.sink (h : N.Clean) (hx : x ∈ N.nodes) :
    ∃ y ∈ N.leaves, N.Reaches x y := by
  let down (x : ℕ) := N.nodes.filter fun y => N.Before x y
  let reach := N.nodes.filter fun v => N.Reaches x v
  obtain ⟨v,hv,lo⟩ := exists_min_image reach (fun v => (down v).card)
    ⟨x,mem_filter.mpr ⟨hx,.refl⟩⟩
  obtain ⟨hn,hp⟩ := mem_filter.mp hv
  refine ⟨v,mem_leaf.mpr ⟨hn,outdeg_zero.mpr ?_⟩,hp⟩
  intro w he
  have hw : w ∈ reach := mem_filter.mpr ⟨he.right,hp.tail he⟩
  have hsub : down w ⊂ down v := by
    refine ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, he.path.trans
      (mem_filter.mp hz).2⟩,?_⟩
    intro back
    exact h.acyc _ (mem_filter.mp (back (mem_filter.mpr ⟨he.right,he.path⟩))).2
  exact (card_lt_card hsub).not_ge (lo w hw)

lemma Clean.leaves (h : N.Clean) : N.leaves.Nonempty := by
  obtain ⟨y,hy,_⟩ := h.sink (root_mem N)
  exact ⟨y,hy⟩

/-- The portion of a partial switching leading to a chosen label set. -/
def traced (N : Network) (A : Finset Arc) (Y : Finset ℕ) : Network :=
  ⟨N.root,A.filter fun e => ∃ y ∈ Y, ReflTransGen (arcRel A) e.2 y⟩

lemma traced_edge : (N.traced A Y).E x y ↔
    (x,y) ∈ A ∧ ∃ z ∈ Y, ReflTransGen (arcRel A) y z := mem_filter

lemma PartialSwitching.origin (h : N.PartialSwitching A) (hb : N.Binary)
    (hx : x ∈ N.nodes) (hn : x ≠ N.root) : ∃ p, (p,x) ∈ A := by
  by_cases hr : x ∈ N.reticulations
  · obtain ⟨⟨u,v⟩,hu⟩ := card_pos.mp (h.2.2 x hr)
    obtain ⟨e,he⟩ := mem_filter.mp hu
    change v = x at he
    exact ⟨u,he ▸ e⟩
  obtain ⟨u,hu⟩ := hb.parent hx hn
  exact ⟨u,h.2.1 (u,x) hu hr⟩

lemma Part.loose (h : N.Part P) (hb : N.Binary) : P.Loose :=
  h.below.loose hb h.reach h.leaves

lemma traced_core (hb : N.Clean) (s : A ⊆ N.arcs)
    (q : ∀ v ∈ N.nodes, v ≠ N.root → ∃ p, (p,v) ∈ A)
    (hy : Y ⊆ N.leaves) (hn : Y.Nonempty) :
    N.Part (N.traced A Y) ∧ (N.traced A Y).leaves = Y := by
  have sub : (N.traced A Y).Below N := ⟨rfl,(filter_subset _ _).trans s⟩
  have cle := sub.clean hb
  have walk (v) (hv : v ∈ (N.traced A Y).nodes) (ne : v ≠ N.root) :
      ∃ y ∈ Y, ReflTransGen (arcRel A) v y := by
    rcases mem_nodes.mp hv with hr|⟨u,hu⟩|⟨u,hu⟩
    · exact (ne hr).elim
    · obtain ⟨e,y,hy',hp⟩ := traced_edge.mp hu
      exact ⟨y,hy',.head e hp⟩
    exact (traced_edge.mp hu).2
  have hc : (N.traced A Y).Rooted := by
    apply cle.rooted
    intro v hv he
    obtain ⟨u,hu⟩ := q _ (sub.nodes hv) he
    exact ⟨u,traced_edge.mpr ⟨hu,walk _ hv he⟩⟩
  have inside : Y ⊆ (N.traced A Y).leaves := by
    intro v hv
    obtain ⟨hn',ho⟩ := mem_leaf.mp (hy hv)
    refine mem_leaf.mpr ⟨?_,Nat.eq_zero_of_le_zero ((sub.out_le _).trans ho.le)⟩
    by_cases he : v = N.root
    · subst v; exact root_mem _
    obtain ⟨u,hu⟩ := q _ hn' he
    have e : (N.traced A Y).E u v := traced_edge.mpr ⟨hu,v,hv,.refl⟩
    exact e.right
  have eq : (N.traced A Y).leaves = Y := by
    refine Subset.antisymm ?_ inside
    intro v hv
    obtain ⟨nv,lv⟩ := mem_leaf.mp hv
    by_cases he : v = N.root
    · obtain ⟨y,hy⟩ := hn
      have hm := (mem_leaf.mp (inside hy)).1
      rw [hc.root_tip (show (N.traced A Y).outDegree (N.traced A Y).root = 0 from
        he ▸ lv),mem_singleton] at hm
      rwa [show v = y from he.trans hm.symm]
    obtain ⟨y,hy,hp⟩ := walk _ nv he
    rcases hp.cases_head with e|⟨u,hu,path⟩
    · exact e.symm ▸ hy
    exact (outdeg_zero.mp lv _ (traced_edge.mpr ⟨hu,y,hy,path⟩)).elim
  exact ⟨⟨sub,hc,eq.symm ▸ hy⟩,eq⟩

lemma traced_part (hb : N.Binary) (h : N.PartialSwitching A)
    (hy : Y ⊆ N.leaves) (hn : Y.Nonempty) :
    N.Part (N.traced A Y) ∧ (N.traced A Y).leaves = Y :=
  traced_core hb.clean h.1 (fun _ m n => h.origin hb m n) hy hn

def completeArcs (N P : Network) := P.arcs ∪ N.arcs.filter fun e => e.2 ∉ P.nodes

lemma Part.complete (h : N.Part P) (hb : N.Binary) : N.PartialSwitching (N.completeArcs P) := by
  have keep (e : Arc) (he : P.E e.1 e.2) : e ∈ N.completeArcs P := mem_union_left _ he
  refine ⟨union_subset h.below.2 (filter_subset _ _),?_,?_⟩
  · rintro ⟨x,y⟩ he hn
    change N.E x y at he
    by_cases i : y ∈ P.nodes
    · have ne : y ≠ N.root := by rintro e; exact hb.clean.root _ (e ▸ he)
      obtain ⟨u,hu⟩ := h.reach.parent i (by rw [h.below.1]; exact ne)
      have hi : N.inDegree y = 1 := by
        rcases hb.degree he.right ne with e|e
        · exact e.1
        exact (hn (mem_ret.mpr ⟨he.right,e.1⟩)).elim
      have hx := (parents_unique.mp (parent_of_one hi he) _).mp (h.below.edge hu)
      subst u
      exact keep _ hu
    exact mem_union_right _ (mem_filter.mpr ⟨he,i⟩)
  intro v hv
  obtain ⟨nv,iv⟩ := mem_ret.mp hv
  have ne : v ≠ N.root := by rintro rfl; have := hb.1; omega
  apply card_pos.mpr
  by_cases i : v ∈ P.nodes
  · obtain ⟨u,hu⟩ := h.reach.parent i (by rw [h.below.1]; exact ne)
    exact ⟨(u,v),mem_filter.mpr ⟨keep _ hu,rfl⟩⟩
  obtain ⟨u,hu⟩ := hb.parent nv ne
  exact ⟨(u,v),mem_filter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨hu,i⟩),rfl⟩⟩

lemma Part.traced (h : N.Part P) : N.traced (N.completeArcs P) P.leaves = P := by
  refine edge_ext h.below.1.symm ?_
  intro u v
  rw [traced_edge]
  have back (v y) (hp : ReflTransGen (arcRel (N.completeArcs P)) v y)
      (hy : y ∈ P.nodes) : v ∈ P.nodes := by
    induction hp with
    | refl => exact hy
    | tail _ e ih =>
      rcases mem_union.mp e with e|e
      · exact ih (E.left (N := P) e)
      exact ((mem_filter.mp e).2 hy).elim
  constructor
  · rintro ⟨e,y,hy,hp⟩
    rcases mem_union.mp e with e|e
    · exact e
    exact ((mem_filter.mp e).2 (back _ _ hp (mem_leaf.mp hy).1)).elim
  intro e
  obtain ⟨y,hy,hp⟩ := h.reach.sink e.right
  exact ⟨mem_union_left _ e,y,hy,
    ReflTransGen.mono (show P.E ≤ arcRel (N.completeArcs P) from
      fun _ _ he => mem_union_left _ he) _ _ hp⟩

end
end Network
end LevelOneCover
