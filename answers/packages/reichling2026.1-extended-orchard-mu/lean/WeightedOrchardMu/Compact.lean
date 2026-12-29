module

public import WeightedOrchardMu.Reindex

set_option autoImplicit false

@[expose] public section

namespace WeightedOrchardMu

open Finset

open Circuit

/-- Multiset recovery with no vertex identifiers and no unweighted reticulation count. -/
theorem compact_injective {V U I : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (G : Circuit V) (K : Circuit U) (l : G.Labelling I) (m : K.Labelling I)
    (o : G.Order G.tips) (h : G.compact l = K.compact m) :
    ∃ e : V ≃ U, (∀ i, e (l i).val = (m i).val) ∧
      (∀ x, G.outside x = K.outside (e x)) ∧
      (∀ x y, y ∈ G.child x ↔ e y ∈ K.child (e x)) ∧
      (∀ x y, G.path x y = K.path (e x) (e y)) := by
  obtain ⟨e,he⟩ := same_rows (G.readout l) (K.readout m) h
  have hi (i : I) := match_leaf l m i (he (l i).val)
  have ho (x : V) := (Prod.mk.inj (he x)).1
  have ht : G.tips = (K.pull e).tips := by
    ext x
    rw [pull_tip]
    constructor
    · intro hx
      obtain ⟨i,hx'⟩ := l.surjective ⟨x,hx⟩
      have ha := hi i
      rw [hx'] at ha
      exact (show e x = (m i).val from ha).symm ▸ (m i).property
    · intro hx
      obtain ⟨i,hx'⟩ := m.surjective ⟨e x,hx⟩
      have ha := hi i
      rw [hx'] at ha
      exact (e.injective (show e (l i).val = e x from ha)) ▸ (l i).property
  have hal : G.Aligned (K.pull e) := by
    refine ⟨ht, funext ho, funext (fun x => ?_), fun a ha x => ?_⟩
    · rw [pull_weight]
      exact (Prod.mk.inj (Prod.mk.inj (he x)).2).1
    · obtain ⟨i,hx⟩ := l.surjective ⟨a,ha⟩
      have hc := congrFun (Prod.mk.inj (Prod.mk.inj (he x)).2).2 i
      rw [← hi i, hx] at hc
      exact hc
  obtain ⟨hc,_,hp⟩ := reconstruction G (K.pull e) hal o
  refine ⟨e,hi,ho,fun x y => ?_,fun x y => ?_⟩
  · rw [hc]
    simp only [pull, mem_map_equiv, Equiv.symm_symm]
  · rw [hp]
    rfl

end WeightedOrchardMu
