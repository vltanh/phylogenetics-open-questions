module

public import PLRDiameter.Geometry
public import PLRDiameter.RootifyDefs
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace PLRDiameter

theorem member_le_sum_map {A : Type} (xs : List A) (f : A → Nat)
    {a : A} (ha : a ∈ xs) : f a ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · have hh := ih ha
      simp only [List.map_cons, List.sum_cons]
      omega

theorem member_lt_sum_map {A : Type} (xs : List A) (f : A → Nat)
    (hp : ∀ a ∈ xs, 0 < f a) (hl : 2 ≤ xs.length)
    {a : A} (ha : a ∈ xs) : f a < (xs.map f).sum := by
  cases xs with
  | nil => simp at ha
  | cons x xs =>
    have hx := hp x (by simp)
    have ht : 0 < (xs.map f).sum := by
      have hn : xs ≠ [] := by intro he; simp [he] at hl
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil xs hn
      have hy' := hp y (by simp [hy])
      have hy'' := member_le_sum_map xs f hy
      omega
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [List.map_cons, List.sum_cons]
      omega
    · have hh := member_le_sum_map xs f ha
      simp only [List.map_cons, List.sum_cons]
      omega

namespace GeneTree

variable {G : Type}

theorem branching_of_mem_nodes {t u : GeneTree G} (h : t.Branching)
    (hu : u ∈ t.nodes) : u.Branching := by
  induction t using GeneTree.induct with
  | leaf g =>
    have he : u = .leaf g := by simpa [nodes] using hu
    subst u
    trivial
  | node p e ts ih =>
    simp only [nodes] at hu
    simp only [Branching] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · simpa only [Branching] using h
    · obtain ⟨v, hv, huv⟩ := List.mem_flatMap.mp hu
      exact ih v hv (h.2 v hv) huv

theorem child_leaf_length_lt {p : Path} {e : Event} {ts : List (GeneTree G)}
    (h : (GeneTree.node p e ts).Branching) {u : GeneTree G} (hu : u ∈ ts) :
    u.leaves.length < (GeneTree.node p e ts).leaves.length := by
  simp only [Branching] at h
  have hp : ∀ v ∈ ts, 0 < v.leaves.length := by
    intro v hv
    exact List.length_pos_iff.mpr (leaves_nonempty (h.2 v hv))
  simpa only [leaves, List.length_flatMap] using member_lt_sum_map ts
    (fun v => v.leaves.length) hp h.1 hu

theorem proper_node_leaf_length_lt {t u : GeneTree G} (h : t.Branching)
    (hu : u ∈ t.nodes) (hne : u ≠ t) : u.leaves.length < t.leaves.length := by
  cases t with
  | leaf g => simp [nodes] at hu; exact False.elim (hne hu)
  | node p e ts =>
    simp only [nodes] at hu
    rcases List.mem_cons.mp hu with he | hu
    · exact False.elim (hne he)
    · obtain ⟨v, hv, huv⟩ := List.mem_flatMap.mp hu
      exact lt_of_le_of_lt (leaves_sublist_of_mem_nodes huv).length_le
        (child_leaf_length_lt h hv)

/-- Distinct vertices of a leaf-distinct branching tree have distinct clades.
The list formulation is sufficient for the structural rootification map. -/
theorem nodes_equal_of_leaves_eq {t u v : GeneTree G} (h : t.Branching)
    (hn : t.leaves.Nodup) (hu : u ∈ t.nodes) (hv : v ∈ t.nodes)
    (he : u.leaves = v.leaves) : u = v := by
  classical
  induction t using GeneTree.induct generalizing u v with
  | leaf g =>
    have hu' : u = .leaf g := by simpa [nodes] using hu
    have hv' : v = .leaf g := by simpa [nodes] using hv
    exact hu'.trans hv'.symm
  | node p e ts ih =>
    have hbr : 2 ≤ ts.length ∧ ∀ w ∈ ts, w.Branching := by simpa [Branching] using h
    by_cases hut : u = .node p e ts
    · subst u
      by_contra hne
      have hh := proper_node_leaf_length_lt h hv (Ne.symm hne)
      rw [he] at hh
      omega
    by_cases hvt : v = .node p e ts
    · subst v
      have hh := proper_node_leaf_length_lt h hu hut
      rw [he] at hh
      omega
    simp only [nodes] at hu hv
    obtain ⟨x, hx, hux⟩ := List.mem_flatMap.mp ((List.mem_cons.mp hu).resolve_left hut)
    obtain ⟨y, hy, hvy⟩ := List.mem_flatMap.mp ((List.mem_cons.mp hv).resolve_left hvt)
    have hn' := List.nodup_flatMap.mp (show (ts.flatMap leaves).Nodup by simpa [leaves] using hn)
    by_cases hxy : x = y
    · subst y
      exact ih x hx (hbr.2 x hx) (hn'.1 x hx) hux hvy he
    · have hd : x.leaves.Disjoint y.leaves := hn'.2.forall hx hy hxy
      have hbu := branching_of_mem_nodes (hbr.2 x hx) hux
      obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil u.leaves (leaves_nonempty hbu)
      have hgx := (leaves_sublist_of_mem_nodes hux).subset hg
      have hgy := (leaves_sublist_of_mem_nodes hvy).subset (he ▸ hg)
      exact False.elim (List.disjoint_left.mp hd hgx hgy)

theorem self_isLCA {t : GeneTree G} (h : t.Branching) (hn : t.leaves.Nodup) :
    IsLCA t.leaves t t := by
  refine ⟨self_mem_nodes t, List.Subset.refl _, ?_⟩
  cases t with
  | leaf g => trivial
  | node p e ts =>
    intro u hu hs
    have hh := child_leaf_length_lt h hu
    have hh' := List.Nodup.length_le_of_subset hn hs
    omega

@[simp] theorem leaves_rootify (t : GeneTree G) : (rootify t).leaves = t.leaves := by
  induction t using GeneTree.induct with
  | leaf g => simp [rootify, leaves]
  | node p e ts ih =>
    simp only [rootify, leaves, List.flatMap_map]
    exact congrArg List.flatten (List.map_congr_left (fun x hx => ih x hx))

@[simp] theorem nodes_rootify (t : GeneTree G) :
    (rootify t).nodes = t.nodes.map rootify := by
  induction t using GeneTree.induct with
  | leaf g => simp [rootify, nodes]
  | node p e ts ih =>
    simp only [rootify, nodes, List.map_cons, List.flatMap_map, List.map_flatMap]
    congr 1
    exact congrArg List.flatten (List.map_congr_left (fun x hx => ih x hx))

@[simp] theorem internals_rootify (t : GeneTree G) :
    (rootify t).internals = t.internals.map rootify := by
  induction t using GeneTree.induct with
  | leaf g => simp [rootify, internals]
  | node p e ts ih =>
    simp only [rootify, internals, List.map_cons, List.flatMap_map, List.map_flatMap]
    congr 1
    exact congrArg List.flatten (List.map_congr_left (fun x hx => ih x hx))

theorem rootify_reconciled {S : Finset Path} {σ : G → Path}
    (hS : S.Nonempty) {t : GeneTree G} (h : t.Reconciled S σ) :
    (rootify t).Reconciled S σ := by
  induction t using GeneTree.induct with
  | leaf g => simpa [rootify] using h
  | node p e ts ih =>
    simp only [Reconciled] at h
    simp only [rootify, Reconciled, List.length_map]
    refine ⟨h.1, ?_, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact ih v hv (h.2.1 v hv)
    · obtain ⟨s, hs⟩ := hS
      exact ⟨s, hs, by simp⟩
    · intro u hu
      simp
    · simp

theorem rootify_admissible {S : Finset Path} {σ : G → Path}
    (hS : S.Nonempty) {t : GeneTree G} (h : t.Admissible S σ) :
    (rootify t).Admissible S σ :=
  ⟨rootify_reconciled hS h.1, by simpa using h.2⟩

theorem rootify_injective_on_nodes {t : GeneTree G} (h : t.Branching)
    (hn : t.leaves.Nodup) {u v : GeneTree G}
    (hu : u ∈ t.nodes) (hv : v ∈ t.nodes) (he : rootify u = rootify v) : u = v := by
  apply nodes_equal_of_leaves_eq h hn hu hv
  simpa using congrArg GeneTree.leaves he

theorem rootify_matching {S : Finset Path} {σ : G → Path}
    (hS : S.Nonempty) {t : GeneTree G} (h : t.Admissible S σ) :
    Matching t (rootify t) rootify := by
  intro u hu
  have ha := rootify_admissible hS (admissible_of_mem_nodes h hu)
  have hs := self_isLCA (reconciled_branching ha.1) ha.2
  refine ⟨?_, ?_, ?_⟩
  · rw [nodes_rootify]
    exact List.mem_map.mpr ⟨u, hu, rfl⟩
  · simpa using hs.2.1
  · simpa using hs.2.2

theorem rootify_reverse {S : Finset Path} {σ : G → Path}
    {t : GeneTree G} (h : t.Admissible S σ) :
    ∃ R : GeneTree G → GeneTree G,
      (∀ u ∈ t.nodes, R (rootify u) = u) ∧ Matching (rootify t) t R := by
  classical
  have hx : ∀ z : GeneTree G, z ∈ (rootify t).nodes →
      ∃ u, u ∈ t.nodes ∧ rootify u = z := by
    intro z hz
    rw [nodes_rootify] at hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    exact ⟨u, hu, rfl⟩
  let R : GeneTree G → GeneTree G := fun z =>
    if hz : z ∈ (rootify t).nodes then Classical.choose (hx z hz) else t
  have hR : ∀ u ∈ t.nodes, R (rootify u) = u := by
    intro u hu
    have hz : rootify u ∈ (rootify t).nodes := by
      rw [nodes_rootify]
      exact List.mem_map.mpr ⟨u, hu, rfl⟩
    have hc := Classical.choose_spec (hx (rootify u) hz)
    simp only [R, dif_pos hz]
    exact rootify_injective_on_nodes (reconciled_branching h.1) h.2 hc.1 hu hc.2
  refine ⟨R, hR, ?_⟩
  intro z hz
  obtain ⟨u, hu, rfl⟩ := hx z hz
  rw [hR u hu]
  have ha := admissible_of_mem_nodes h hu
  have hs := self_isLCA (reconciled_branching ha.1) ha.2
  exact ⟨hu, by simpa using hs.2.1, by simpa using hs.2.2⟩

theorem directedPath_rootify (σ : G → Path) (t : GeneTree G) :
    directedPath σ t rootify = mapDepthSum σ t := by
  unfold directedPath mapDepthSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  have hi := internal_of_mem_internals hu
  cases u with
  | leaf g => simp [Internal] at hi
  | node p e ts =>
    simp only [rootify, species]
    rw [pathDistance_symm]
    simp [pathDistance, commonPrefix]

theorem directedPath_reverse (σ : G → Path) (t : GeneTree G)
    (R : GeneTree G → GeneTree G) (hR : ∀ u ∈ t.nodes, R (rootify u) = u) :
    directedPath σ (rootify t) R = mapDepthSum σ t := by
  unfold directedPath mapDepthSum
  rw [internals_rootify, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  have hi := internal_of_mem_internals hu
  simp only [Function.comp_apply, hR u (internal_mem_nodes hu)]
  cases u with
  | leaf g => simp [Internal] at hi
  | node p e ts => simp [rootify, species, pathDistance, commonPrefix]

theorem sum_spec_indicator (xs : List (GeneTree G)) :
    (xs.map fun u => if u.label = .speciation then 1 else 0).sum =
      (xs.filter fun u => u.label == .speciation).length := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    by_cases h : u.label = .speciation <;> simp [h, ih, Nat.add_comm]

theorem directedLabel_rootify (t : GeneTree G) :
    directedLabel t rootify = specCount t := by
  unfold directedLabel specCount
  rw [← sum_spec_indicator]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  have hi := internal_of_mem_internals hu
  cases u with
  | leaf g => simp [Internal] at hi
  | node p e ts => cases e <;> simp [rootify, label]

theorem directedLabel_reverse (t : GeneTree G) (R : GeneTree G → GeneTree G)
    (hR : ∀ u ∈ t.nodes, R (rootify u) = u) :
    directedLabel (rootify t) R = specCount t := by
  unfold directedLabel specCount
  rw [internals_rootify, List.map_map, ← sum_spec_indicator]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  have hi := internal_of_mem_internals hu
  simp only [Function.comp_apply, hR u (internal_mem_nodes hu)]
  cases u with
  | leaf g => simp [Internal] at hi
  | node p e ts => cases e <;> simp [rootify, label]

/-- The two actual LCA matchings realize both cost components simultaneously. -/
theorem rootify_attainment {S : Finset Path} {σ : G → Path}
    (hS : S.Nonempty) {t : GeneTree G} (h : t.Admissible S σ) :
    (rootify t).Admissible S σ ∧
    ∃ R : GeneTree G → GeneTree G,
      Matching t (rootify t) rootify ∧ Matching (rootify t) t R ∧
      totalPath σ t (rootify t) rootify R = 2 * mapDepthSum σ t ∧
      totalLabel t (rootify t) rootify R = 2 * specCount t := by
  obtain ⟨R, hR, hm⟩ := rootify_reverse h
  refine ⟨rootify_admissible hS h, R, rootify_matching hS h, hm, ?_, ?_⟩
  · simp only [totalPath, directedPath_rootify, directedPath_reverse σ t R hR]
    omega
  · simp only [totalLabel, directedLabel_rootify, directedLabel_reverse t R hR]
    omega

end GeneTree
end PLRDiameter
