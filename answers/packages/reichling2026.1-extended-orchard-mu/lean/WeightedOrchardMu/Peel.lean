module

public import WeightedOrchardMu.Anchors

set_option autoImplicit false

@[expose] public section

namespace WeightedOrchardMu

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Circuit

variable {G H : Circuit V} {S : Finset V} {x t p a : V}

lemma Known.force (k : Known G H S) (r : G.ready S p) : H.child p ⊆ S := by
  obtain ⟨hp, hc, a, ha, hu⟩ := r
  have ua : G.sole S a p := ⟨ha, hp, hu⟩
  have hw := (k.cost_eq p).symm.trans (cost_ready k.gc hp hc)
  have hn := (k.size_eq p).symm.trans (size_ready k.gc hp hc)
  rcases fork_or_unary k.leaf hp with ⟨ht,hc0⟩ | ⟨ht,_⟩
  · exact small_fork k.hc k.other hp (hw.trans hc0) (hn.trans ht)
  have hd := arity_le k.hc k.other hp
  have he := fork_or_unary k.other hp
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (H.child p).card = 1 by omega)
  have hpos : 0 < H.charge p := by omega
  intro y hy
  rw [hz, mem_singleton] at hy
  subst y
  by_contra ho
  have hp1 := (k.port_eq (hc ha) p).symm.trans (port_ready k.gc hp hc (hc ha))
  rw [ite_eq_left ha, H.port_rec hp (hc ha), hz, sum_singleton] at hp1
  have hle := ua.lower (hc ha) ho ((k.port_eq (hc ha) z).trans hp1)
  rw [k.cost_eq z] at hle
  rw [H.cost_rec hp, hz, sum_singleton] at hw
  omega

lemma Known.extend (k : Known G H S) (r : G.ready S p) : Known G H (insert p S) := by
  have hc' := k.force r
  obtain ⟨hp, hc, a, ha, hu⟩ := r
  have e : G.child p = H.child p := by
    ext t
    by_cases ht : t ∈ S
    · have h := k.port_eq ht p
      rw [port_ready k.gc hp hc ht, port_ready k.hc hp hc' ht] at h
      by_cases g : t ∈ G.child p <;> by_cases f : t ∈ H.child p <;> simp [g,f] at *
    · exact iff_of_false (fun h => ht (hc h)) (fun h => ht (hc' h))
  have g : G.charge p = H.charge p :=
    (cost_ready k.gc hp hc).symm.trans ((k.cost_eq p).trans (cost_ready k.hc hp hc'))
  have u : G.sole S a p := ⟨ha, hp, hu⟩
  have v := k.sole_eq (hc ha) u e
  refine ⟨?_, ?_, k.leaf.trans (subset_insert _ _), k.other.trans (subset_insert _ _),
    k.ext, k.weights, ?_, ?_, ?_⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact hc.trans (subset_insert _ _)
    · exact (k.gc y h).trans (subset_insert _ _)
  · intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact hc'.trans (subset_insert _ _)
    · exact (k.hc y h).trans (subset_insert _ _)
  · intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact e
    · exact k.children y h
  · intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact g
    · exact k.charges y h
  · intro y hy x
    rcases mem_insert.mp hy with rfl | h
    · have j := k.port_eq (hc ha) x
      rw [u.port_at, v.port_at] at j
      exact Nat.add_left_cancel j
    · exact k.columns y h x

lemma tip (h : x ∈ G.tips) : G.child x = ∅ ∧ G.charge x = 0 := by
  have e := (mem_filter.mp h).2
  have f := G.shape x
  rw [e, card_empty] at f
  exact ⟨e, by omega⟩

lemma Aligned.start (h : G.Aligned H) : Known G H G.tips := by
  have h' : H.tips ⊆ G.tips := h.1.symm.subset
  have h'' : G.tips ⊆ H.tips := h.1.subset
  refine ⟨?_, ?_, Subset.rfl, h', h.2.1, h.2.2.1, ?_, ?_, h.2.2.2⟩
  · intro y hy
    rw [(tip hy).1]
    exact empty_subset _
  · intro y hy
    rw [(tip (h'' hy)).1]
    exact empty_subset _
  · exact fun y hy => (tip hy).1.trans (tip (h'' hy)).1.symm
  · exact fun y hy => (tip hy).2.trans (tip (h'' hy)).2.symm

lemma Order.finish (o : G.Order S) (k : Known G H S) : Known G H univ := by
  induction o with
  | done => exact k
  | step r _ ih => exact ih (k.extend r)

/-- Only the first network needs a peeling order. -/
theorem reconstruction (G H : Circuit V) (h : G.Aligned H) (o : G.Order G.tips) :
    G.child = H.child ∧ G.charge = H.charge ∧ G.path = H.path := by
  have k := o.finish h.start
  exact ⟨funext fun y => k.children y (mem_univ y), funext fun y => k.charges y (mem_univ y),
    funext fun x => funext fun a => k.columns a (mem_univ a) x⟩

end Circuit
end WeightedOrchardMu
