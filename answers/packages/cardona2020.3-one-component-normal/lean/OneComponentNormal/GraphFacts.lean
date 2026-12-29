module

public import OneComponentNormal.GraphIso

@[expose] public noncomputable section

namespace OneComponentNormal.Network

open Core
variable {X : Finset ℕ} {k : ℕ} {G H : Network X k} {f g : G.V → Core}

theorem node_size (t : Core) : t.nodes.card = t.size := by
  induction t <;> simp_all [nodes, size, add_comm]

/-- `lem:structure` Each vertex is reachable and the order follows from the leaf count. -/
theorem graph_structure {X : Finset ℕ} {k : ℕ} (G : Network X k) :
    (∀ v ∈ G.verts, Relation.ReflTransGen G.Edge G.root v) ∧
      G.verts.card + 1 = 2 * X.card := by
  obtain ⟨f, h⟩ := G.exists_read
  constructor
  · intro v hv
    have step : ∀ u ∈ G.verts,
        f v ∈ (f u).nodes → Relation.ReflTransGen G.Edge u v := by
      apply downward
      intro u hu ih he
      rw [nodes_expand, (h u hu).1, Multiset.bind_map, Multiset.mem_add] at he
      rcases he with he | he
      · have heq := h.injective _ hv _ hu (Multiset.mem_singleton.mp he)
        rw [heq]
      · obtain ⟨w, hw, hmem⟩ := Multiset.mem_bind.mp he
        exact .head hw (ih w hw hmem)
    apply step _ G.root_mem
    rw [h.nodes_eq]
    exact Multiset.mem_map_of_mem _ hv
  · have hc := size_formula (f G.root)
    rw [← node_size, h.nodes_eq, Multiset.card_map, h.leaves, h.marks,
      Multiset.card_add, Finset.card_val, Finset.card_val, Finset.card_sdiff_of_subset G.subset] at hc
    have := Finset.card_le_card G.subset
    omega

/-- `lem:iso` Network isomorphisms preserve the set of reticulation taxa. -/
theorem iso_labels {X : Finset ℕ} {k : ℕ} {G H : Network X k} (hi : G.Iso H) :
    G.D = H.D := by
  obtain ⟨f, hf, hc⟩ := G.canonical_read
  obtain ⟨g, hg, hd⟩ := H.canonical_read
  have h := (iso_iff_root hf hg hc hd).mp hi
  have hd' : X \ G.D = X \ H.D :=
    Finset.val_injective (hf.leaves.symm.trans ((congrArg leaves h).trans hg.leaves))
  simpa only [Finset.sdiff_sdiff_eq_self G.subset, Finset.sdiff_sdiff_eq_self H.subset] using
    congrArg (fun A => X \ A) hd'

end OneComponentNormal.Network
