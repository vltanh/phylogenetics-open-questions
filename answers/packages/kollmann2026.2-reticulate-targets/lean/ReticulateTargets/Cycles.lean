module

public import ReticulateTargets.Divide

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H : Network} {x y z u v w a b : ℕ} {e : Arc}

lemma cycle_mono (sub : B.arcs ⊆ N.arcs) : cycleArcs B ⊆ cycleArcs N := by
  intro f hf
  obtain ⟨he,hb⟩ := mem_cycle.mp hf
  refine mem_cycle.mpr ⟨sub he,fun hn => hb ⟨he,fun p => hn.2 ?_⟩⟩
  exact TransGen.mono (show undirected (B.arcs.erase f) ≤ undirected (N.arcs.erase f) from
    fun _ _ t => t.imp (fun q => erase_subset_erase _ sub q)
      (fun q => erase_subset_erase _ sub q)) _ _ p

lemma Link.top_in (_l : B.Link H.root H) : B.arcs ⊆ (B.fill H.root H).arcs := by
  rw [fill_self_root];exact subset_union_left

lemma Link.bot_in (_l : B.Link H.root H) : H.arcs ⊆ (B.fill H.root H).arcs := by
  rw [fill_self_root];exact subset_union_right

lemma cycle_proj (h : e ∈ cycleArcs N) (he : e ∈ B.arcs)
    (c : B.Clean) (f : ℕ → ℕ) (fix : ∀ a ∈ B.nodes, f a = a)
    (p : ∀ ⦃u v⦄, N.E u v → B.E u v ∨ f u = f v) : e ∈ cycleArcs B := by
  have hc := mem_cycle.mp h
  have a : B.E e.1 e.2 := he
  have hn : TransGen (undirected (N.arcs.erase e)) e.1 e.2 :=
    by_contra fun g => hc.2 ⟨hc.1,g⟩
  have proj {u v} (t : (u,v) ∈ N.arcs.erase e) : UPath (B.arcs.erase e) (f u) (f v) := by
    obtain ⟨ne,hf⟩ := mem_erase.mp t
    rcases p hf with k|k
    · rw [fix _ k.left,fix _ k.right]
      exact .single (Or.inl (mem_erase.mpr ⟨ne,k⟩))
    rw [k]
  have all {u v} (t : TransGen (undirected (N.arcs.erase e)) u v) :
      UPath (B.arcs.erase e) (f u) (f v) := by
    induction t with
    | single k => exact k.elim (fun h => proj h) (fun h => (proj h).rev)
    | tail _ k ih => exact ih.trans (k.elim (fun h => proj h) (fun h => (proj h).rev))
  have r := all hn
  rw [fix _ a.left,fix _ a.right] at r
  exact mem_cycle.mpr ⟨he,fun g => g.2 (strict_of_ne r (c.ne a))⟩

lemma Link.cycle (l : B.Link H.root H) (hb : B.Binary) (hh : H.Binary) :
    cycleArcs (B.fill H.root H) = cycleArcs B ∪ cycleArcs H := by
  refine Subset.antisymm ?_ (union_subset (cycle_mono l.top_in) (cycle_mono l.bot_in))
  have step {u v : ℕ} (e : (B.fill H.root H).E u v) : B.E u v ∨ H.E u v := by
    rw [fill_self_root] at e;exact mem_union.mp e
  intro e he
  rcases step (u := e.1) (v := e.2) (mem_cycle.mp he).1 with t|t
  · refine mem_union_left _ (cycle_proj he t hb.clean
      (fun a => if a ∈ B.nodes then a else H.root)
      (fun a ha => by simp [ha]) ?_)
    have eq (a : ℕ) (ha : a ∈ H.nodes) :
        (if a ∈ B.nodes then a else H.root) = H.root := by
      split
      · exact l.apart _ ‹_› ha
      rfl
    intro u v q
    exact (step q).imp_right fun k => (eq _ k.left).trans (eq _ k.right).symm
  refine mem_union_right _ (cycle_proj he t hh.clean
    (fun a => if a ∈ H.nodes then a else H.root)
    (fun a ha => by simp [ha]) ?_)
  have eq (a : ℕ) (ha : a ∈ B.nodes) :
      (if a ∈ H.nodes then a else H.root) = H.root := by
    split
    · exact l.apart _ ha ‹_›
    rfl
  intro u v q
  exact (step q).symm.imp_right fun k => (eq _ k.left).trans (eq _ k.right).symm

lemma Link.disjoint (l : B.Link H.root H) : Disjoint B.arcs H.arcs :=
  disjoint_left.mpr fun ⟨_,_⟩ e f => l.free e (E.left f)

lemma Link.less (l : B.Link H.root H) (b : B.arcs ≠ ∅) (k : H.arcs ≠ ∅) :
    B.arcs.card < (B.fill H.root H).arcs.card ∧
      H.arcs.card < (B.fill H.root H).arcs.card := by
  rw [fill_self_root]
  change B.arcs.card < (B.arcs ∪ H.arcs).card ∧ H.arcs.card < (B.arcs ∪ H.arcs).card
  rw [card_union_of_disjoint l.disjoint]
  have := card_pos.mpr (ne_empty_iff_nonempty.mp b)
  have := card_pos.mpr (ne_empty_iff_nonempty.mp k)
  omega

end
end Network
end ReticulateTargets
