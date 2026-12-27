module

public import LevelOneCover.Short

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma OneParent.compare (o : N.OneParent) (p : N.Reaches a z) (q : N.Reaches b z) :
    N.Reaches a b ∨ N.Reaches b a := by
  induction p with
  | refl => exact Or.inr q
  | tail p f ih =>
    rcases q.cases_tail with e|⟨v,t,g⟩
    · exact Or.inl (e.symm ▸ p.tail f)
    exact ih (o g f ▸ t)

lemma OneParent.laminar (o : N.OneParent) (d : Y ⊆ N.nodes)
    (a : Z ∈ N.deck Y) (b : K ∈ N.deck Y) (j : x ∈ Z) (k : x ∈ K) :
    Z ⊆ K ∨ K ⊆ Z := by
  obtain ⟨_,u,rfl⟩ := (mem_deck d).mp a
  obtain ⟨_,v,rfl⟩ := (mem_deck d).mp b
  rcases o.compare (mem_cluster.mp j).2 (mem_cluster.mp k).2 with p|p
  · exact Or.inr fun _ l => mem_cluster.mpr ⟨(mem_cluster.mp l).1,p.trans (mem_cluster.mp l).2⟩
  exact Or.inl fun _ l => mem_cluster.mpr ⟨(mem_cluster.mp l).1,p.trans (mem_cluster.mp l).2⟩

lemma OneParent.unique_pair (o : N.OneParent) (d : Y ⊆ N.nodes) (l : Y.card = 3)
    (a : Z ∈ N.deck Y) (b : K ∈ N.deck Y) (e : Z.card = 2) (f : K.card = 2) :
    Z = K := by
  have sub : ∀ U ∈ N.deck Y, U ⊆ Y := by
    intro U h
    obtain ⟨_,_,rfl⟩ := (mem_deck d).mp h
    exact filter_subset _ _
  have cap := card_le_card (union_subset (sub _ a) (sub _ b))
  have eq := card_union_add_card_inter Z K
  obtain ⟨x,r⟩ := card_pos.mp (show 0 < (Z ∩ K).card by omega)
  rcases o.laminar d a b (mem_inter.mp r).1 (mem_inter.mp r).2 with t|t
  · exact eq_of_subset_of_card_le t (by omega)
  exact (eq_of_subset_of_card_le t (by omega)).symm

lemma Tree.represented (t : N.Tree) (k : N.PickAt p e)
    (d : Y ⊆ N.leaves) (a : p.1 ∈ Y) (b : p.2 ∈ Y) :
    {p.1,p.2} ∈ N.deck Y := by
  obtain ⟨u,f,g,h,j⟩ := t.from_pair k.ne ((t.changes p).mp k.changes).2
  exact fork_cluster t.1 f g h j k.ne d a b

lemma Tree.triple_meeting (h : N.Tree) (t : T.Tree) (c : T.leaves.card = 3)
    (s : MinimalReduction N S) (hit : (T.reduce S).arcs = ∅) :
    ∃ Z, Z ∈ N.deck T.leaves ∧ Z ∈ T.deck T.leaves ∧ Z.card = 2 := by
  have ne : T.arcs ≠ ∅ := by
    intro e
    rw [empty_leaves e,card_singleton] at c
    contradiction
  induction S generalizing N with
  | nil => exact (ne hit).elim
  | cons p S ih =>
    obtain ⟨e,k⟩ := s.first
    rcases T.pick_cases p with f|⟨_,b⟩
    · rw [reduce_cons,f] at hit
      have r := s.tail h.1
      have d := lost_label (h.1.pick p) t.1 r hit ne
      rw [← h.pick_deck p d]
      exact ih (h.pick p) r hit
    exact ⟨_,h.represented k (lost_label h.1 t.1 s hit ne) b.first b.second,
      ((t.changes p).mp b.changes).2,by simp [b.ne]⟩

lemma Tree.conflict (h : N.Tree) (t : T.Tree) (s : MinimalReduction N S)
    (d : T.leaves = {a,b,x}) (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x)
    (f : {a,b} ∈ N.deck T.leaves) (g : {b,x} ∈ T.deck T.leaves) :
    (T.reduce S).arcs ≠ ∅ := by
  intro hit
  have c : T.leaves.card = 3 := card_eq_three.mpr ⟨_,_,_,ab,ax,bx,d⟩
  obtain ⟨Z,k,u,q⟩ := h.triple_meeting t c s hit
  have ne : T.arcs ≠ ∅ := by intro e;rw [empty_leaves e,card_singleton] at c; contradiction
  have m := (lost_label h.1 t.1 s hit ne).trans N.leaf_nodes
  have eq := (h.one.unique_pair m c f k (by simp [ab]) q).trans
    (t.one.unique_pair T.leaf_nodes c u g q (by simp [bx]))
  have bad : a ∈ ({b,x} : Finset ℕ) := eq ▸ mem_insert_self _ _
  simp [ab,ax] at bad

end
end Network
end LevelOneCover
