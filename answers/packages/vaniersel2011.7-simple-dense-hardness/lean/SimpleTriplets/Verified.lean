module
public import SimpleTriplets.Defs
import all SimpleTriplets.Defs
public section

namespace SimpleTriplets

private def compatible (A B : Taxa) : Prop := Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

private theorem clade_subset {t : Tree} {C : Taxa} (h : C ∈ t.clades) : C ⊆ t.labels := by
  induction t with
  | leaf x =>
    simp only [Tree.clades.eq_1, Finset.mem_singleton] at h
    subst C
    exact Finset.Subset.rfl
  | fork a b ia ib =>
    simp only [Tree.clades.eq_2, Finset.mem_insert, Finset.mem_union] at h
    simp only [Tree.labels.eq_2]
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ia h).trans Finset.subset_union_left
    · exact (ib h).trans Finset.subset_union_right

private theorem labels_clade (t : Tree) : t.labels ∈ t.clades := by
  cases t <;> simp [Tree.labels, Tree.clades]

private theorem compatible_clades {t : Tree} (ht : t.valid) {C D : Taxa}
    (hC : C ∈ t.clades) (hD : D ∈ t.clades) : compatible C D := by
  induction t with
  | leaf x =>
    simp only [Tree.clades.eq_1, Finset.mem_singleton] at hC hD
    subst C D
    exact Or.inr (Or.inl Finset.Subset.rfl)
  | fork a b ia ib =>
    have hDsub := clade_subset hD
    simp only [Tree.valid.eq_2] at ht
    simp only [Tree.clades.eq_2, Finset.mem_insert, Finset.mem_union] at hC hD
    rcases hC with rfl | hC | hC
    · exact Or.inr (Or.inr (hDsub))
    · rcases hD with rfl | hD | hD
      · exact Or.inr (Or.inl ((clade_subset hC).trans Finset.subset_union_left))
      · exact ia ht.1 hC hD
      · exact Or.inl (ht.2.2.mono (clade_subset hC) (clade_subset hD))
    · rcases hD with rfl | hD | hD
      · exact Or.inr (Or.inl ((clade_subset hC).trans Finset.subset_union_right))
      · exact Or.inl (ht.2.2.symm.mono (clade_subset hC) (clade_subset hD))
      · exact ib ht.2.1 hC hD

private theorem clade_of_compatible (t : Tree) {C : Taxa} (hc : C.Nonempty)
    (hs : C ⊆ t.labels) (h : ∀ D ∈ t.clades, compatible C D) : C ∈ t.clades := by
  induction t with
  | leaf x =>
    have he : C = {x} := Finset.Subset.antisymm hs (by
      obtain ⟨y, hy⟩ := hc
      have hx : y = x := Finset.mem_singleton.mp (hs hy)
      subst y
      exact Finset.singleton_subset_iff.mpr hy)
    simp [Tree.clades.eq_1, he]
  | fork a b ia ib =>
    simp only [Tree.labels.eq_2] at hs
    simp only [Tree.clades.eq_2, Finset.mem_insert, Finset.mem_union] at h ⊢
    by_cases ha : C ⊆ a.labels
    · exact Or.inr (Or.inl (ia ha (fun D hD => h D (Or.inr (Or.inl hD)))))
    by_cases hb : C ⊆ b.labels
    · exact Or.inr (Or.inr (ib hb (fun D hD => h D (Or.inr (Or.inr hD)))))
    obtain ⟨x, hx, hxa⟩ := Finset.not_subset.mp ha
    obtain ⟨y, hy, hyb⟩ := Finset.not_subset.mp hb
    have hxb := (Finset.mem_union.mp (hs hx)).resolve_left hxa
    have hya := (Finset.mem_union.mp (hs hy)).resolve_right hyb
    have hCa := h a.labels (Or.inr (Or.inl (labels_clade a)))
    have hCb := h b.labels (Or.inr (Or.inr (labels_clade b)))
    have haC := (hCa.resolve_left (fun hd => Finset.disjoint_left.mp hd hy hya)).resolve_left ha
    have hbC := (hCb.resolve_left (fun hd => Finset.disjoint_left.mp hd hx hxb)).resolve_left hb
    exact Or.inl (hs.antisymm (Finset.union_subset haC hbC))

private theorem data_mem {a b : Tree} {s : Taxa} {z : Nat} :
    (s,z) ∈ Data a b ↔
      s ⊆ a.labels ∧ z ∈ a.labels ∧ s.card = 3 ∧ z ∈ s ∧
        ∃ D ∈ a.clades ∪ b.clades, z ∉ D ∧ s.erase z ⊆ D := by
  classical
  simp only [Data, Finset.mem_filter]
  change ((s,z) ∈ a.labels.powerset ×ˢ a.labels ∧ _) ↔ _
  rw [Finset.mem_product, Finset.mem_powerset]
  tauto

private theorem compatible_of_sn {a b : Tree} (hx : a.labels = b.labels) {C : Taxa}
    (hs : C ⊆ a.labels) (hn : SN (Data a b) C) {D : Taxa}
    (hD : D ∈ a.clades ∪ b.clades) : compatible C D := by
  classical
  by_cases hd : Disjoint C D
  · exact Or.inl hd
  by_cases hCD : C ⊆ D
  · exact Or.inr (Or.inl hCD)
  by_cases hDC : D ⊆ C
  · exact Or.inr (Or.inr hDC)
  obtain ⟨x, hxC, hxD⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨y, hyC, hyD⟩ := Finset.not_subset.mp hCD
  obtain ⟨z, hzD, hzC⟩ := Finset.not_subset.mp hDC
  have hxy : x ≠ y := fun h => hyD (h ▸ hxD)
  have hxz : x ≠ z := fun h => hzC (h ▸ hxC)
  have hyz : y ≠ z := fun h => hzC (h ▸ hyC)
  have hsD : D ⊆ a.labels := by
    rcases Finset.mem_union.mp hD with hD | hD
    · exact clade_subset hD
    · rw [hx]
      exact clade_subset hD
  let s : Taxa := {x,y,z}
  have hcard : s.card = 3 := by simp [s, hxy, hxz, hyz]
  have hinside : s ∩ C = {x,y} := by
    ext w
    simp [s, hxC, hyC, hzC]
  have herase : s.erase y = {x,z} := by
    ext w
    simp only [s, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hwy, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact (hwy rfl).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hxy, Or.inl rfl⟩
      · exact ⟨hyz.symm, Or.inr (Or.inr rfl)⟩
  have htrip : (s,y) ∈ Data a b := data_mem.mpr
    ⟨by
      rw [show s = insert x (insert y {z}) from rfl, Finset.insert_subset_iff, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨hs hxC, hs hyC, hsD hzD⟩, hs hyC, hcard, by simp [s],
      D, hD, hyD, by
        rw [herase, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hxD, hzD⟩⟩
  exact False.elim (hn _ htrip (by simp [hinside, hxy]) hyC)

private theorem sn_of_compatible {a b : Tree} {C : Taxa}
    (h : ∀ D ∈ a.clades ∪ b.clades, compatible C D) : SN (Data a b) C := by
  classical
  intro t ht hcard hzC
  rcases t with ⟨s,z⟩
  obtain ⟨_, _, hs3, hzs, D, hD, hzD, hsub⟩ := data_mem.mp ht
  have hz : z ∈ s ∩ C := Finset.mem_inter.mpr ⟨hzs, hzC⟩
  change (s ∩ C).card = 2 at hcard
  have hnonempty : ((s ∩ C).erase z).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hz]
    omega
  obtain ⟨x, hx⟩ := hnonempty
  have hxC := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hx)).2
  have hxD := hsub (Finset.mem_erase.mpr
    ⟨Finset.ne_of_mem_erase hx, (Finset.mem_inter.mp (Finset.mem_of_mem_erase hx)).1⟩)
  have hnot : ¬ s ⊆ C := by
    intro hsc
    have he := Finset.inter_eq_left.mpr hsc
    rw [he, hs3] at hcard
    omega
  obtain ⟨y, hy, hyC⟩ := Finset.not_subset.mp hnot
  have hyz : y ≠ z := fun e => hyC (e.symm ▸ hzC)
  have hyD := hsub (Finset.mem_erase.mpr ⟨hyz, hy⟩)
  rcases h D hD with hd | hCD | hDC
  · exact Finset.disjoint_left.mp hd hxC hxD
  · exact hzD (hCD hzC)
  · exact hyC (hDC hyD)

/-- The SN-sets of a complete two-tree union are the shared clades, for nonempty subsets. -/
theorem common_clade_test (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (C : Taxa) (hc : C.Nonempty) (hs : C ⊆ a.labels) :
    SN (Data a b) C ↔ C ∈ a.clades ∩ b.clades := by
  rw [Finset.mem_inter]
  constructor
  · intro h
    exact ⟨clade_of_compatible a hc hs (fun D hD =>
      compatible_of_sn hx hs h (Finset.mem_union_left _ hD)),
      clade_of_compatible b hc (hx ▸ hs) (fun D hD =>
      compatible_of_sn hx hs h (Finset.mem_union_right _ hD))⟩
  · rintro ⟨hCa, hCb⟩
    apply sn_of_compatible
    intro D hD
    rcases Finset.mem_union.mp hD with hD | hD
    · exact compatible_clades ha hCa hD
    · exact compatible_clades hb hCb hD

/-- A pair without shared proper nonsingleton clades has no such SN-set. -/
theorem prime_sn_trivial (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (hp : NoSharedCluster a b) {C : Taxa}
    (hc : C.Nonempty) (hs : C ⊆ a.labels) (h : SN (Data a b) C) :
    C.card ≤ 1 ∨ C = a.labels :=
  hp C ((common_clade_test a b ha hb hx C hc hs).mp h)

/-- A one-unit overhead after doubling the optimum preserves all threshold answers. -/
theorem threshold_of_double_bounds {h r : Nat} (hl : 2*h ≤ r) (hu : r ≤ 2*h+1) (k : Nat) :
    h ≤ k ↔ r ≤ 2*k+1 := by
  omega

end SimpleTriplets
