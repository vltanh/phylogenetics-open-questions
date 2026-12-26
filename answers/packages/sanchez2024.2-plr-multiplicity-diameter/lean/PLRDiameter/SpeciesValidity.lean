module

public import PLRDiameter.SpeciesDefs
public import PLRDiameter.Geometry

@[expose] public section

namespace PLRDiameter.SpeciesShape

theorem leaves_nonempty (S : SpeciesShape) (p : Path) : S.leaves p ≠ [] := by
  induction S generalizing p with
  | tip => simp [leaves]
  | fork l r il ir =>
      intro h
      exact il _ (List.append_eq_nil_iff.mp h).1

theorem leaves_prefix (S : SpeciesShape) (p : Path) {s : Path}
    (hs : s ∈ S.leaves p) : p.IsPrefix s := by
  induction S generalizing p with
  | tip =>
      have he : s = p := by simpa [leaves] using hs
      subst s
      exact List.prefix_refl _
  | fork l r il ir =>
      rcases List.mem_append.mp hs with hl | hr
      · exact (show p.IsPrefix (p ++ [false]) from ⟨[false], rfl⟩).trans (il _ hl)
      · exact (show p.IsPrefix (p ++ [true]) from ⟨[true], rfl⟩).trans (ir _ hr)

theorem leaves_nodup (S : SpeciesShape) (p : Path) : (S.leaves p).Nodup := by
  induction S generalizing p with
  | tip => simp [leaves]
  | fork l r il ir =>
      rw [leaves, List.nodup_append]
      refine ⟨il _, ir _, ?_⟩
      intro a ha b hb he
      subst b
      exact branches_disjoint p a
        ⟨leaves_prefix l _ ha, leaves_prefix r _ hb⟩

theorem leaves_prefixfree (S : SpeciesShape) (p : Path) {a b : Path}
    (ha : a ∈ S.leaves p) (hb : b ∈ S.leaves p) (hab : a.IsPrefix b) : a = b := by
  induction S generalizing p with
  | tip =>
      have ha' : a = p := by simpa [leaves] using ha
      have hb' : b = p := by simpa [leaves] using hb
      exact ha'.trans hb'.symm
  | fork l r il ir =>
      rcases List.mem_append.mp ha with hal | har
      <;> rcases List.mem_append.mp hb with hbl | hbr
      · exact il _ hal hbl
      · exact False.elim (branches_disjoint p b
          ⟨(leaves_prefix l _ hal).trans hab, leaves_prefix r _ hbr⟩)
      · exact False.elim (branches_disjoint p b
          ⟨leaves_prefix l _ hbl, (leaves_prefix r _ har).trans hab⟩)
      · exact ir _ har hbr

theorem self_mem_vertices (S : SpeciesShape) (p : Path) : p ∈ S.vertices p := by
  cases S <;> simp [vertices]

theorem vertices_prefix (S : SpeciesShape) (p : Path) {v : Path}
    (hv : v ∈ S.vertices p) : p.IsPrefix v := by
  induction S generalizing p with
  | tip =>
      have he : v = p := by simpa [vertices] using hv
      subst v
      exact List.prefix_refl _
  | fork l r il ir =>
      rcases List.mem_cons.mp hv with he | hv
      · subst v
        exact List.prefix_refl _
      · rcases List.mem_append.mp hv with hl | hr
        · exact (show p.IsPrefix (p ++ [false]) from ⟨[false], rfl⟩).trans (il _ hl)
        · exact (show p.IsPrefix (p ++ [true]) from ⟨[true], rfl⟩).trans (ir _ hr)

theorem vertices_nodup (S : SpeciesShape) (p : Path) : (S.vertices p).Nodup := by
  induction S generalizing p with
  | tip => simp [vertices]
  | fork l r il ir =>
      rw [vertices, List.nodup_cons]
      constructor
      · intro hp
        rcases List.mem_append.mp hp with hl | hr
        · have hlen := (vertices_prefix l _ hl).length_le
          simp only [List.length_append, List.length_singleton] at hlen
          omega
        · have hlen := (vertices_prefix r _ hr).length_le
          simp only [List.length_append, List.length_singleton] at hlen
          omega
      · rw [List.nodup_append]
        refine ⟨il _, ir _, ?_⟩
        intro a ha b hb he
        subst b
        exact branches_disjoint p a
          ⟨vertices_prefix l _ ha, vertices_prefix r _ hb⟩

theorem leaf_mem_vertices (S : SpeciesShape) (p : Path) {s : Path}
    (hs : s ∈ S.leaves p) : s ∈ S.vertices p := by
  induction S generalizing p with
  | tip => simpa [leaves, vertices] using hs
  | fork l r il ir =>
      rcases List.mem_append.mp hs with hl | hr
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (il _ hl))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ir _ hr))

theorem vertex_has_leaf (S : SpeciesShape) (p : Path) {v : Path}
    (hv : v ∈ S.vertices p) : ∃ s ∈ S.leaves p, v.IsPrefix s := by
  induction S generalizing p with
  | tip =>
      have he : v = p := by simpa [vertices] using hv
      subst v
      exact ⟨p, by simp [leaves], List.prefix_refl _⟩
  | fork l r il ir =>
      rcases List.mem_cons.mp hv with he | hv
      · subst v
        obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil ((l.fork r).leaves p)
          (leaves_nonempty _ _)
        exact ⟨s, hs, leaves_prefix _ _ hs⟩
      · rcases List.mem_append.mp hv with hl | hr
        · obtain ⟨s, hs, hvs⟩ := il _ hl
          exact ⟨s, List.mem_append_left _ hs, hvs⟩
        · obtain ⟨s, hs, hvs⟩ := ir _ hr
          exact ⟨s, List.mem_append_right _ hs, hvs⟩

/-- Every ancestor of a leaf below the current root is an actual shape vertex. -/
theorem vertex_of_prefix_leaf (S : SpeciesShape) (p : Path) {v s : Path}
    (hp : p.IsPrefix v) (hs : s ∈ S.leaves p) (hv : v.IsPrefix s) :
    v ∈ S.vertices p := by
  induction S generalizing p v s with
  | tip =>
      have hs' : s = p := by simpa [leaves] using hs
      subst s
      have he : v = p := hv.eq_of_length_le hp.length_le
      simp [vertices, he]
  | fork l r il ir =>
      by_cases he : v = p
      · simpa [he] using self_mem_vertices (l.fork r) p
      have hlen : p.length + 1 ≤ v.length := by
        have hle := hp.length_le
        have hne : p.length ≠ v.length := by
          intro h
          exact he (hp.eq_of_length h).symm
        omega
      rcases List.mem_append.mp hs with hl | hr
      · have hchild : (p ++ [false]).IsPrefix v :=
          List.prefix_of_prefix_length_le (leaves_prefix l _ hl) hv (by simpa using hlen)
        exact List.mem_cons_of_mem _
          (List.mem_append_left _ (il _ hchild hl hv))
      · have hchild : (p ++ [true]).IsPrefix v :=
          List.prefix_of_prefix_length_le (leaves_prefix r _ hr) hv (by simpa using hlen)
        exact List.mem_cons_of_mem _
          (List.mem_append_right _ (ir _ hchild hr hv))

/-- Every actual vertex is a leaf or has both actual child vertices. -/
theorem vertex_leaf_or_children (S : SpeciesShape) (p : Path) {v : Path}
    (hv : v ∈ S.vertices p) :
    v ∈ S.leaves p ∨
      ((v ++ [false]) ∈ S.vertices p ∧ (v ++ [true]) ∈ S.vertices p) := by
  induction S generalizing p with
  | tip => exact Or.inl (by simpa [leaves, vertices] using hv)
  | fork l r il ir =>
      rcases List.mem_cons.mp hv with he | hv
      · subst v
        exact Or.inr
          ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_vertices l _)),
           List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_vertices r _))⟩
      · rcases List.mem_append.mp hv with hl | hr
        · rcases il _ hl with hleaf | ⟨hf, ht⟩
          · exact Or.inl (List.mem_append_left _ hleaf)
          · exact Or.inr
              ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hf),
               List.mem_cons_of_mem _ (List.mem_append_left _ ht)⟩
        · rcases ir _ hr with hleaf | ⟨hf, ht⟩
          · exact Or.inl (List.mem_append_right _ hleaf)
          · exact Or.inr
              ⟨List.mem_cons_of_mem _ (List.mem_append_right _ hf),
               List.mem_cons_of_mem _ (List.mem_append_right _ ht)⟩

theorem species_leafSet (S : SpeciesShape) : Species S.leafSet := by
  constructor
  · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil (S.leaves []) (leaves_nonempty S [])
    exact ⟨s, List.mem_toFinset.mpr hs⟩
  constructor
  · intro a ha b hb hab
    exact leaves_prefixfree S [] (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  · intro p hp
    obtain ⟨s, hs, hps⟩ := hp
    have hv : p ∈ S.vertices [] := vertex_of_prefix_leaf S [] List.nil_prefix
      (List.mem_toFinset.mp hs) hps
    rcases vertex_leaf_or_children S [] hv with hl | ⟨hf, ht⟩
    · exact Or.inl (List.mem_toFinset.mpr hl)
    · obtain ⟨a, ha, hpa⟩ := vertex_has_leaf S [] hf
      obtain ⟨b, hb, hpb⟩ := vertex_has_leaf S [] ht
      exact Or.inr
        ⟨⟨a, List.mem_toFinset.mpr ha, hpa⟩, ⟨b, List.mem_toFinset.mpr hb, hpb⟩⟩

theorem speciesNodes_leafSet (S : SpeciesShape) :
    speciesNodes S.leafSet = (S.vertices []).toFinset := by
  ext p
  rw [mem_speciesNodes]
  simp only [leafSet, List.mem_toFinset]
  constructor
  · rintro ⟨s, hs, hps⟩
    exact vertex_of_prefix_leaf S [] List.nil_prefix hs hps
  · exact vertex_has_leaf S []

end PLRDiameter.SpeciesShape
