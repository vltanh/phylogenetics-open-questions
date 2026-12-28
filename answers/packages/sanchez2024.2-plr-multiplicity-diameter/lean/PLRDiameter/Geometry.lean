module

public import PLRDiameter.Counting

@[expose] public section

namespace PLRDiameter

theorem mem_prefixes (p s : Path) : p ∈ prefixes s ↔ p.IsPrefix s := by
  induction s generalizing p with
  | nil => simp [prefixes]
  | cons b s ih =>
      cases p with
      | nil => simp [prefixes]
      | cons a p => simp [prefixes, ih, List.cons_prefix_cons, eq_comm, and_comm]

theorem prefixes_nodup (s : Path) : (prefixes s).Nodup := by
  induction s with
  | nil => simp [prefixes]
  | cons b s ih =>
      simp only [prefixes, List.nodup_cons]
      constructor
      · simp
      · exact ih.map (fun _ _ h => List.cons.inj h |>.2)

theorem prefixes_length (s : Path) : (prefixes s).length = s.length + 1 := by
  induction s with
  | nil => simp [prefixes]
  | cons b s ih => simp [prefixes, ih]

theorem mem_speciesNodes (S : Finset Path) (p : Path) :
    p ∈ speciesNodes S ↔ ∃ s ∈ S, p.IsPrefix s := by
  simp [speciesNodes, mem_prefixes]

theorem commonPrefix_eq_left {p q : Path} (h : p.IsPrefix q) :
    commonPrefix p q = p := by
  induction p generalizing q with
  | nil => simp [commonPrefix]
  | cons a p ih =>
      cases q with
      | nil => simp at h
      | cons b q =>
          obtain ⟨hab, htail⟩ := List.cons_prefix_cons.mp h
          subst b
          simp [commonPrefix, ih htail]

theorem commonPrefix_symm (p q : Path) : commonPrefix p q = commonPrefix q p := by
  induction p generalizing q with
  | nil => cases q <;> simp [commonPrefix]
  | cons a p ih =>
      cases q with
      | nil => simp [commonPrefix]
      | cons b q =>
          by_cases h : a = b
          · subst b; simp [commonPrefix, ih]
          · simp [commonPrefix, h, Ne.symm h]

theorem pathDistance_symm (p q : Path) : pathDistance p q = pathDistance q p := by
  simp only [pathDistance, commonPrefix_symm p q]
  omega

theorem pathDistance_of_prefix {p q : Path} (h : p.IsPrefix q) :
    pathDistance p q = q.length - p.length := by
  have := h.length_le
  simp only [pathDistance, commonPrefix_eq_left h]
  omega

theorem branches_disjoint (p s : Path) :
    ¬ ((p ++ [false]).IsPrefix s ∧ (p ++ [true]).IsPrefix s) := by
  rintro ⟨hf, ht⟩
  have hp : (p ++ [false]).IsPrefix (p ++ [true]) :=
    List.prefix_of_prefix_length_le hf ht (by simp)
  have he := hp.eq_of_length (by simp)
  simpa using he

theorem separated_no_common {p a b s : Path} (h : GeneTree.separates p a b)
    (ha : a.IsPrefix s) (hb : b.IsPrefix s) : False := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact branches_disjoint p s ⟨h₁.trans ha, h₂.trans hb⟩
  · exact branches_disjoint p s ⟨h₁.trans hb, h₂.trans ha⟩

theorem flatMap_sublist_of_mem {A B : Type} (f : A → List B)
    {x : A} {xs : List A} (h : x ∈ xs) : (f x).Sublist (xs.flatMap f) := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact List.sublist_append_left _ _
      · exact (ih h).trans (List.sublist_append_right _ _)

theorem list_length_le_sum_pos {A : Type} (xs : List A) (f : A → Nat)
    (h : ∀ x ∈ xs, 0 < f x) : xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

theorem nodup_subset_singleton_length {A : Type} {q : List A} {g : A}
    (h : q.Nodup) (hs : q ⊆ [g]) : q.length ≤ 1 := by
  cases q with
  | nil => simp
  | cons x xs =>
      have hx : x = g := by simpa using hs (by simp : x ∈ x :: xs)
      have he : xs = [] := by
        by_contra hn
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil xs hn
        have hy' : y = g := by simpa using hs (by simp [hy] : y ∈ x :: xs)
        have := (List.nodup_cons.mp h).1
        apply this
        simpa [hx, hy'] using hy
      simp [he]

namespace GeneTree

variable {G : Type}

theorem self_mem_nodes (t : GeneTree G) : t ∈ t.nodes := by
  cases t <;> simp [nodes]

theorem internal_mem_nodes {t u : GeneTree G} (h : u ∈ t.internals) : u ∈ t.nodes := by
  induction t using GeneTree.induct with
  | leaf g => simp [internals] at h
  | node p e ts ih =>
      simp only [internals] at h
      simp only [nodes]
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · obtain ⟨v, hv, huv⟩ := List.mem_flatMap.mp h
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, hv, ih v hv huv⟩)

theorem internal_of_mem_internals {t u : GeneTree G} (h : u ∈ t.internals) : u.Internal := by
  induction t using GeneTree.induct with
  | leaf g => simp [internals] at h
  | node p e ts ih =>
      simp only [internals] at h
      rcases List.mem_cons.mp h with rfl | h
      · simp [Internal]
      · obtain ⟨v, hv, huv⟩ := List.mem_flatMap.mp h
        exact ih v hv huv

theorem leaves_sublist_of_mem_nodes {t u : GeneTree G} (h : u ∈ t.nodes) :
    u.leaves.Sublist t.leaves := by
  induction t using GeneTree.induct with
  | leaf g =>
      have he : u = .leaf g := by simpa [nodes] using h
      subst u
      exact List.Sublist.refl _
  | node p e ts ih =>
      simp only [nodes] at h
      simp only [leaves]
      rcases List.mem_cons.mp h with rfl | h
      · simp [leaves]
      · obtain ⟨v, hv, huv⟩ := List.mem_flatMap.mp h
        exact (ih v hv huv).trans (flatMap_sublist_of_mem leaves hv)

theorem reconciled_of_mem_nodes {S : Finset Path} {σ : G → Path} {t u : GeneTree G}
    (h : t.Reconciled S σ) (hu : u ∈ t.nodes) : u.Reconciled S σ := by
  induction t using GeneTree.induct with
  | leaf g =>
      have he : u = .leaf g := by simpa [nodes] using hu
      subst u
      exact h
  | node p e ts ih =>
      simp only [Reconciled] at h
      simp only [nodes] at hu
      rcases List.mem_cons.mp hu with rfl | hu
      · simpa only [Reconciled] using h
      · obtain ⟨v, hv, huv⟩ := List.mem_flatMap.mp hu
        exact ih v hv (h.2.1 v hv) huv

theorem admissible_of_mem_nodes {S : Finset Path} {σ : G → Path} {t u : GeneTree G}
    (h : t.Admissible S σ) (hu : u ∈ t.nodes) : u.Admissible S σ :=
  ⟨reconciled_of_mem_nodes h.1 hu, h.2.sublist (leaves_sublist_of_mem_nodes hu)⟩

theorem leaf_species_mem {S : Finset Path} {σ : G → Path} {t : GeneTree G}
    (h : t.Reconciled S σ) {g : G} (hg : g ∈ t.leaves) : σ g ∈ S := by
  induction t using GeneTree.induct with
  | leaf x =>
      have he : g = x := by simpa [leaves] using hg
      subst g
      simpa only [Reconciled] using h
  | node p e ts ih =>
      simp only [Reconciled] at h
      simp only [leaves] at hg
      obtain ⟨u, hu, hgu⟩ := List.mem_flatMap.mp hg
      exact ih u hu (h.2.1 u hu) hgu

theorem map_prefix_leaves {S : Finset Path} {σ : G → Path} {t : GeneTree G}
    (h : t.Reconciled S σ) {g : G} (hg : g ∈ t.leaves) :
    (t.species σ).IsPrefix (σ g) := by
  induction t using GeneTree.induct with
  | leaf x =>
      have he : g = x := by simpa [leaves] using hg
      subst g
      exact List.prefix_refl _
  | node p e ts ih =>
      simp only [Reconciled] at h
      simp only [leaves] at hg
      obtain ⟨u, hu, hgu⟩ := List.mem_flatMap.mp hg
      exact (h.2.2.2.1 u hu).trans (ih u hu (h.2.1 u hu) hgu)

theorem internal_two_leaves {t : GeneTree G} (h : t.Branching) (hi : t.Internal) :
    2 ≤ t.leaves.length := by
  cases t with
  | leaf g => exact False.elim hi
  | node p e ts =>
      simp only [Branching] at h
      have hs := list_length_le_sum_pos ts (fun u => u.leaves.length)
        (fun u hu => List.length_pos_iff.mpr (leaves_nonempty (h.2 u hu)))
      have he : (GeneTree.node p e ts).leaves.length =
          (ts.map fun u => u.leaves.length).sum := by simp [leaves, List.length_flatMap]
      rw [he]
      exact h.1.trans hs

theorem matching_internal {S : Finset Path} {σ : G → Path}
    {a b : GeneTree G} {M : GeneTree G → GeneTree G}
    (ha : a.Admissible S σ) (hm : a.Matching b M)
    {u : GeneTree G} (hu : u ∈ a.internals) : (M u).Internal := by
  have hun := internal_mem_nodes hu
  have hv := admissible_of_mem_nodes ha hun
  have htwo := internal_two_leaves (reconciled_branching hv.1) (internal_of_mem_internals hu)
  have hsub := (hm u hun).2.1
  cases hMu : M u with
  | node p e ts => simp [Internal]
  | leaf g =>
      have hlen := nodup_subset_singleton_length hv.2 (by simpa [hMu, leaves] using hsub)
      omega

theorem pure_internal_duplication {S : Finset Path} {σ : G → Path}
    {t : GeneTree G} (h : t.Reconciled S σ) (hi : t.Internal)
    {s : Path} (hp : ∀ g ∈ t.leaves, σ g = s) : t.label = .duplication := by
  cases t with
  | leaf g => exact False.elim hi
  | node p e ts =>
      simp only [Reconciled] at h
      cases e with
      | duplication => rfl
      | speciation =>
          obtain ⟨l, r, rfl, hsep⟩ := h.2.2.2.2 rfl
          have hl := h.2.1 l (by simp)
          have hr := h.2.1 r (by simp)
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l.leaves (leaves_nonempty (reconciled_branching hl))
          obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil r.leaves (leaves_nonempty (reconciled_branching hr))
          have hxs := hp x (by simp [leaves, hx])
          have hys := hp y (by simp [leaves, hy])
          exact False.elim (separated_no_common hsep
            (hxs ▸ map_prefix_leaves hl hx) (hys ▸ map_prefix_leaves hr hy))

theorem pure_lca_duplication {S : Finset Path} {σ : G → Path}
    {q : List G} {b v : GeneTree G} (hv : v.Reconciled S σ)
    (hi : v.Internal) (hm : IsLCA q b v) (hq : q ≠ [])
    {s : Path} (hp : ∀ g ∈ q, σ g = s) : v.label = .duplication := by
  cases v with
  | leaf g => exact False.elim hi
  | node p e ts =>
      simp only [Reconciled] at hv
      cases e with
      | duplication => rfl
      | speciation =>
          obtain ⟨l, r, rfl, hsep⟩ := hv.2.2.2.2 rfl
          have hl := hv.2.1 l (by simp)
          have hr := hv.2.1 r (by simp)
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil q hq
          have hxlr : x ∈ l.leaves ∨ x ∈ r.leaves := by
            simpa [leaves] using hm.2.1 hx
          rcases hxlr with hxl | hxr
          · apply False.elim
            apply hm.2.2 l (by simp)
            intro y hy
            have hylr : y ∈ l.leaves ∨ y ∈ r.leaves := by
              simpa [leaves] using hm.2.1 hy
            rcases hylr with hyl | hyr
            · exact hyl
            · exact False.elim (separated_no_common hsep
                (hp x hx ▸ map_prefix_leaves hl hxl)
                (hp y hy ▸ map_prefix_leaves hr hyr))
          · apply False.elim
            apply hm.2.2 r (by simp)
            intro y hy
            have hylr : y ∈ l.leaves ∨ y ∈ r.leaves := by
              simpa [leaves] using hm.2.1 hy
            rcases hylr with hyl | hyr
            · exact False.elim (separated_no_common hsep
                (hp y hy ▸ map_prefix_leaves hl hyl)
                (hp x hx ▸ map_prefix_leaves hr hxr))
            · exact hyr

end GeneTree

end PLRDiameter
