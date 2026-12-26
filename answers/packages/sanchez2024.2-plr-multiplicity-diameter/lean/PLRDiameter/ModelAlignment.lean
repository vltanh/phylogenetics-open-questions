module

public import PLRDiameter.Geometry

@[expose] public section

namespace PLRDiameter.GeneTree

variable {G : Type}

/-- Every contained query has an actual LCA under the local stopping criterion. -/
theorem lca_exists (q : List G) (t : GeneTree G) (hq : q ⊆ t.leaves) :
    ∃ v, IsLCA q t v := by
  classical
  induction t using GeneTree.induct with
  | leaf g => exact ⟨.leaf g, self_mem_nodes _, hq, trivial⟩
  | node p e ts ih =>
      by_cases hc : ∃ u ∈ ts, q ⊆ u.leaves
      · obtain ⟨u, hu, hqu⟩ := hc
        obtain ⟨v, hv⟩ := ih u hu hqu
        refine ⟨v, ?_, hv.2⟩
        simp only [nodes]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u, hu, hv.1⟩)
      · refine ⟨.node p e ts, self_mem_nodes _, hq, ?_⟩
        intro u hu hqu
        exact hc ⟨u, hu, hqu⟩

/-- Equal leaf populations always admit actual LCA matching functions. -/
theorem matching_exists {a b : GeneTree G} (hab : a.leaves ⊆ b.leaves) :
    ∃ M, Matching a b M := by
  classical
  have hex (u : GeneTree G) (hu : u ∈ a.nodes) : ∃ v, IsLCA u.leaves b v :=
    lca_exists u.leaves b (fun _ hg => hab ((leaves_sublist_of_mem_nodes hu).subset hg))
  let M := fun u => if hu : u ∈ a.nodes then Classical.choose (hex u hu) else b
  refine ⟨M, ?_⟩
  intro u hu
  simpa [M, hu] using Classical.choose_spec (hex u hu)

/-- The local LCA stopping criterion sends a singleton query to that exact leaf. -/
theorem singleton_lca {g : G} {b v : GeneTree G}
    (h : IsLCA [g] b v) : v = .leaf g := by
  cases v with
  | leaf x =>
      have hx : g = x := by simpa [leaves] using h.2.1 (by simp : g ∈ [g])
      subst x
      rfl
  | node p e ts =>
      have hg : g ∈ ts.flatMap leaves := by
        simpa [leaves] using h.2.1 (by simp : g ∈ [g])
      obtain ⟨u, hu, hgu⟩ := List.mem_flatMap.mp hg
      exact False.elim (h.2.2 u hu (by simpa using hgu))

/-- Every matched leaf contributes zero to both original PLR components. -/
theorem matching_leaf_costs {g : G} {a b : GeneTree G}
    {M : GeneTree G → GeneTree G} (σ : G → Path)
    (h : Matching a b M) (hg : GeneTree.leaf g ∈ a.nodes) :
    M (.leaf g) = .leaf g ∧
    pathDistance ((GeneTree.leaf g).species σ) ((M (.leaf g)).species σ) = 0 ∧
    (GeneTree.leaf g).label = (M (.leaf g)).label := by
  have he : M (.leaf g) = .leaf g := singleton_lca (by simpa [leaves] using h _ hg)
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    simpa using pathDistance_of_prefix (List.prefix_refl ((GeneTree.leaf g).species σ))
  · rw [he]

/-- Branch separation forces every speciation to map to an internal species vertex. -/
theorem speciation_maps_internal {S : Finset Path} {σ : G → Path}
    {t : GeneTree G} (hS : Species S) (ht : t.Reconciled S σ)
    (he : t.label = .speciation) : t.species σ ∉ S := by
  cases t with
  | leaf g => simp [label] at he
  | node p e ts =>
      cases e with
      | duplication => simp [label] at he
      | speciation =>
          simp only [species]
          intro hp
          simp only [Reconciled] at ht
          obtain ⟨l, r, hts, hsep⟩ := ht.2.2.2.2 (by trivial)
          subst ts
          have hl := ht.2.1 l (by simp)
          have hr := ht.2.1 r (by simp)
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l.leaves
            (leaves_nonempty (reconciled_branching hl))
          obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil r.leaves
            (leaves_nonempty (reconciled_branching hr))
          have hpx : p.IsPrefix (σ x) :=
            (ht.2.2.2.1 l (by simp)).trans (map_prefix_leaves hl hx)
          have hpy : p.IsPrefix (σ y) :=
            (ht.2.2.2.1 r (by simp)).trans (map_prefix_leaves hr hy)
          have ex := hS.2.1 p hp (σ x) (leaf_species_mem hl hx) hpx
          have ey := hS.2.1 p hp (σ y) (leaf_species_mem hr hy) hpy
          exact separated_no_common hsep
            (ex ▸ map_prefix_leaves hl hx) (ey ▸ map_prefix_leaves hr hy)

end PLRDiameter.GeneTree
