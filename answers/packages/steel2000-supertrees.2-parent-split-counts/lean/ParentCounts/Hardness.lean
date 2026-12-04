module
public import ParentCounts.Hierarchy

/-! Marker quartets and the characterization of binary uniqueness. -/

public noncomputable section
namespace ParentCounts
open Finset
attribute [local instance] Classical.propDecidable

theorem marker_size (x : Side) (z a b : ℕ) :
    (marker x z a b).card ≤ (x.erase z).card := by
  exact Finset.card_image_le

private theorem insert_compatible {x : Side} {o : ℕ} {h : Hierarchy} {u : Side}
    (ht : topology x o h) (hu : u.Nonempty) (hsub : u ⊆ x.erase o)
    (hcomp : ∀ a ∈ h, Disjoint u a ∨ u ⊆ a ∨ a ⊆ u) :
    topology x o (insert u h) := by
  obtain ⟨ho, hroot, hbounds, hleaf, hlam, _⟩ := ht
  have bound' (s : Side) (hs : s ∈ insert u h) : s.Nonempty ∧ s ⊆ x.erase o := by
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨hu, hsub⟩
    · exact hbounds s hs
  have leaf' (t : ℕ) (ht' : t ∈ x.erase o) : {t} ∈ insert u h :=
    Finset.mem_insert_of_mem (hleaf t ht')
  have lam' (a : Side) (ha : a ∈ insert u h) (b : Side) (hb : b ∈ insert u h) :
      Disjoint a b ∨ a ⊆ b ∨ b ⊆ a := by
    rcases Finset.mem_insert.mp ha with ha | ha
    · subst a
      rcases Finset.mem_insert.mp hb with hb | hb
      · subst b
        exact Or.inr (Or.inl subset_rfl)
      · exact hcomp b hb
    · rcases Finset.mem_insert.mp hb with hb | hb
      · subst b
        rcases hcomp a ha with hd | hs | hs
        · exact Or.inl hd.symm
        · exact Or.inr (Or.inr hs)
        · exact Or.inr (Or.inl hs)
      · exact hlam a ha b hb
  refine ⟨ho, Finset.mem_insert_of_mem hroot, bound', leaf', lam', ?_⟩
  intro s hs hsize
  exact parts_partition hsize (fun t ht' => leaf' t ((bound' s hs).2 ht'))
    (fun a ha => (bound' a ha).1) lam'

private theorem combine_parts {x : Side} {o : ℕ} {h : Hierarchy} {s a b d : Side}
    (ht : topology x o h) (hsh : s ∈ h) (hsize : 1 < s.card)
    (ha : a ∈ parts s h) (hb : b ∈ parts s h) (hd : d ∈ parts s h)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    topology x o (insert (a ∪ b) h) ∧ a ∪ b ∉ h := by
  obtain ⟨hah, has, hmaxa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbh, hbs, _⟩ := Finset.mem_filter.mp hb
  obtain ⟨hdh, hds, _⟩ := Finset.mem_filter.mp hd
  have disjoint := (ht.2.2.2.2.2 s hsh hsize).2.2.2
  have hsub : a ∪ b ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.union_subset
      (Finset.ssubset_iff_subset_ne.mp has).1 (Finset.ssubset_iff_subset_ne.mp hbs).1, ?_⟩
    intro he
    obtain ⟨v, hv⟩ := (ht.2.2.1 d hdh).1
    have hvs : v ∈ a ∪ b := he.symm ▸ (Finset.ssubset_iff_subset_ne.mp hds).1 hv
    rcases Finset.mem_union.mp hvs with hva | hvb
    · exact Finset.disjoint_left.mp (disjoint a ha d hd had) hva hv
    · exact Finset.disjoint_left.mp (disjoint b hb d hd hbd) hvb hv
  have haUnion : a ⊂ a ∪ b := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
    intro he
    obtain ⟨v, hv⟩ := (ht.2.2.1 b hbh).1
    exact Finset.disjoint_left.mp (disjoint a ha b hb hab)
      (he.symm ▸ (Finset.mem_union.mpr (Or.inr hv) : v ∈ a ∪ b)) hv
  refine ⟨insert_compatible ht ((ht.2.2.1 a hah).1.mono Finset.subset_union_left)
    ((Finset.ssubset_iff_subset_ne.mp hsub).1.trans (ht.2.2.1 s hsh).2) ?_,
    fun hu => hmaxa ⟨a ∪ b, hu, haUnion, hsub⟩⟩
  intro y hy
  rcases ht.2.2.2.2.1 s hsh y hy with hdis | hsy | hys
  · exact Or.inl (hdis.mono_left (Finset.ssubset_iff_subset_ne.mp hsub).1)
  · exact Or.inr (Or.inl ((Finset.ssubset_iff_subset_ne.mp hsub).1.trans hsy))
  · by_cases he : y = s
    · exact Or.inr (Or.inl (he.symm ▸ (Finset.ssubset_iff_subset_ne.mp hsub).1))
    · obtain ⟨p, hp, hyp⟩ := part_covering hy (Finset.ssubset_iff_subset_ne.mpr ⟨hys, he⟩)
      by_cases hpa : p = a
      · exact Or.inr (Or.inr (hyp.trans (hpa.symm ▸ Finset.subset_union_left)))
      by_cases hpb : p = b
      · exact Or.inr (Or.inr (hyp.trans (hpb.symm ▸ Finset.subset_union_right)))
      exact Or.inl ((Finset.disjoint_union_left.mpr
        ⟨disjoint a ha p hp (fun he => hpa he.symm), disjoint b hb p hp (fun he => hpb he.symm)⟩).mono_right hyp)

private theorem hierarchy_subset_powerset {x : Side} {o : ℕ} {h : Hierarchy}
    (ht : topology x o h) : h ⊆ x.powerset := by
  intro s hs
  exact Finset.mem_powerset.mpr ((ht.2.2.1 s hs).2.trans (Finset.erase_subset _ _))

private theorem binary_refinement {x : Side} {o : ℕ} {h : Hierarchy} (ht : topology x o h) :
    ∃ t, h ⊆ t ∧ topology x o t ∧ binary t := by
  let candidates := x.powerset.powerset.filter fun t => h ⊆ t ∧ topology x o t
  have exists_candidate : candidates.Nonempty :=
    ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hierarchy_subset_powerset ht), subset_rfl, ht⟩⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image candidates Finset.card exists_candidate
  obtain ⟨_, hht, htop⟩ := Finset.mem_filter.mp ht
  refine ⟨t, hht, htop, fun s hs hsize => ?_⟩
  by_contra hne
  have hparts := htop.2.2.2.2.2 s hs hsize
  have big : 2 < (parts s t).card := by have := hparts.1; omega
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp big
  obtain ⟨hnew, hfresh⟩ := combine_parts htop hs hsize ha hb hd hab had hbd
  have hsub : h ⊆ insert (a ∪ b) t := hht.trans (Finset.subset_insert _ _)
  have hmem : insert (a ∪ b) t ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hierarchy_subset_powerset hnew), hsub, hnew⟩
  have le := hmax _ hmem
  rw [Finset.card_insert_of_notMem hfresh] at le
  omega

private theorem distinct_binary_refinements {x : Side} {o : ℕ} {h : Hierarchy}
    (ht : topology x o h) (hn : ¬ binary h) :
    ∃ r₁ r₂, h ⊆ r₁ ∧ h ⊆ r₂ ∧ topology x o r₁ ∧ topology x o r₂ ∧
      binary r₁ ∧ binary r₂ ∧ r₁ ≠ r₂ := by
  unfold binary at hn
  push Not at hn
  obtain ⟨s, hs, hsize, hne⟩ := hn
  have hparts := ht.2.2.2.2.2 s hs hsize
  have big : 2 < (parts s h).card := by have := hparts.1; omega
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp big
  have h₁ := (combine_parts ht hs hsize ha hb hd hab had hbd).1
  have h₂ := (combine_parts ht hs hsize ha hd hb had hab hbd.symm).1
  obtain ⟨r₁, hsub₁, ht₁, hb₁⟩ := binary_refinement h₁
  obtain ⟨r₂, hsub₂, ht₂, hb₂⟩ := binary_refinement h₂
  refine ⟨r₁, r₂, (Finset.subset_insert _ _).trans hsub₁, (Finset.subset_insert _ _).trans hsub₂,
    ht₁, ht₂, hb₁, hb₂, ?_⟩
  intro he
  have h₁r : a ∪ b ∈ r₁ := hsub₁ (Finset.mem_insert_self _ _)
  have h₂r : a ∪ d ∈ r₁ := he.symm ▸ hsub₂ (Finset.mem_insert_self _ _)
  have hlam := ht₁.2.2.2.2.1 _ h₁r _ h₂r
  have disjoint := hparts.2.2.2
  rcases hlam with hdis | hinc | hinc
  · obtain ⟨v, hv⟩ := (ht.2.2.1 a (Finset.mem_filter.mp ha).1).1
    exact Finset.disjoint_left.mp hdis (Finset.mem_union_left _ hv) (Finset.mem_union_left _ hv)
  · obtain ⟨v, hv⟩ := (ht.2.2.1 b (Finset.mem_filter.mp hb).1).1
    rcases Finset.mem_union.mp (hinc (Finset.mem_union_right _ hv)) with hva | hvd
    · exact Finset.disjoint_left.mp (disjoint a ha b hb hab) hva hv
    · exact Finset.disjoint_left.mp (disjoint b hb d hd hbd) hv hvd
  · obtain ⟨v, hv⟩ := (ht.2.2.1 d (Finset.mem_filter.mp hd).1).1
    rcases Finset.mem_union.mp (hinc (Finset.mem_union_right _ hv)) with hva | hvb
    · exact Finset.disjoint_left.mp (disjoint a ha d hd had) hva hv
    · exact Finset.disjoint_left.mp (disjoint b hb d hd hbd) hvb hv

private theorem parentForRules_mem {x : Side} {o : ℕ} {qs : Finset Split}
    {mode : Bool} {h : Hierarchy} :
    h ∈ parentsForRules x o qs mode ↔
      topology x o h ∧ (mode = true → binary h) ∧ ∀ q ∈ qs, realizes h q := by
  constructor
  · intro hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hierarchy_subset_powerset ht.1), ht⟩

private theorem realizes_mono {h t : Hierarchy} {q : Split} (hle : h ⊆ t) :
    realizes h q → realizes t q := by
  rintro ⟨s, hsh, hq⟩
  exact ⟨s, hle hsh, hq⟩

private theorem support_eq_card {p : Finset Hierarchy} {s : Side} :
    support p s = p.card ↔ ∀ h ∈ p, s ∈ h := by
  constructor
  · intro he h hh
    have eq : p.filter (s ∈ ·) = p :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq he.symm)
    have hfilter : h ∈ p.filter (s ∈ ·) := eq.symm ▸ hh
    exact (Finset.mem_filter.mp hfilter).2
  · intro hall
    unfold support
    rw [Finset.filter_true_of_mem]
    exact hall

private theorem restrict_topology {x y : Side} {o : ℕ} {h : Hierarchy}
    (ht : topology x o h) (ho : o ∈ y) (hy : y ⊆ x) (hsize : (y.erase o).Nonempty) :
    topology y o (projection h (y.erase o)) := by
  have hsub := Finset.erase_subset_erase o hy
  apply topology_core ho
  · exact mem_projection.mpr
      ⟨hsize, x.erase o, ht.2.1, Finset.inter_eq_right.mpr hsub⟩
  · intro s hs
    obtain ⟨hn, a, ha, rfl⟩ := mem_projection.mp hs
    exact ⟨hn, Finset.inter_subset_right⟩
  · intro t ht'
    have hleaf := ht.2.2.2.1 t (hsub ht')
    exact mem_projection.mpr ⟨by simp, {t}, hleaf, Finset.inter_eq_left.mpr
      (Finset.singleton_subset_iff.mpr ht')⟩
  · intro s hs u hu
    obtain ⟨_, a, ha, rfl⟩ := mem_projection.mp hs
    obtain ⟨_, b, hb, rfl⟩ := mem_projection.mp hu
    rcases ht.2.2.2.2.1 a ha b hb with hd | hab | hba
    · exact Or.inl (hd.mono Finset.inter_subset_left Finset.inter_subset_left)
    · exact Or.inr (Or.inl (Finset.inter_subset_inter hab subset_rfl))
    · exact Or.inr (Or.inr (Finset.inter_subset_inter hba subset_rfl))

private theorem restrict_realizes {x y : Side} {o : ℕ} {h : Hierarchy} {q : Split}
    (ht : topology x o h) (hq : q.1 ∪ q.2 ⊆ y) (hq₁ : q.1.Nonempty) (hq₂ : q.2.Nonempty)
    (hr : realizes h q) : realizes (projection h (y.erase o)) q := by
  obtain ⟨a, ha, he⟩ := hr
  have outside : o ∉ a := fun hm => Finset.notMem_erase o x ((ht.2.2.1 a ha).2 hm)
  have cap : (a ∩ y.erase o) ∩ (q.1 ∪ q.2) = a ∩ (q.1 ∪ q.2) := by
    ext t
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, fun he => outside (he ▸ h.1), hq h.2⟩, h.2⟩
  have hn : (a ∩ y.erase o).Nonempty := by
    suffices ((a ∩ y.erase o) ∩ (q.1 ∪ q.2)).Nonempty from this.mono Finset.inter_subset_left
    rw [cap]
    rcases he with he | he
    · rwa [he]
    · rwa [he]
  refine ⟨a ∩ y.erase o, mem_projection.mpr ⟨hn, a, ha, rfl⟩, ?_⟩
  rwa [cap]

private theorem attach_cherry {x : Side} {z a b : ℕ} {h : Hierarchy}
    (ht : topology x z h) (ha : a ∉ x) (hb : b ∉ x) (hab : a ≠ b) :
    ∃ r, topology (insert a (insert b x)) z r ∧ h ⊆ r ∧ {a,b} ∈ r := by
  let y := insert a (insert b x)
  let marks : Hierarchy := {{a,b}, {a}, {b}}
  let combined := h ∪ marks
  let r := insert (y.erase z) combined
  have haz : a ≠ z := fun he => ha (he.symm ▸ ht.1)
  have hbz : b ≠ z := fun he => hb (he.symm ▸ ht.1)
  have root : y.erase z = x.erase z ∪ {a,b} := by
    ext t
    simp only [y, Finset.mem_erase, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    by_cases hta : t = a <;> by_cases htb : t = b <;> simp [hta, htb, haz, hbz]
  have bounds_marks (s : Side) (hs : s ∈ marks) : s.Nonempty ∧ s ⊆ {a,b} := by
    rcases (by simpa [marks] using hs : s = {a,b} ∨ s = {a} ∨ s = {b}) with rfl | rfl | rfl <;> simp
  have old_marks : Disjoint (x.erase z) {a,b} := by
    rw [Finset.disjoint_left]
    intro v hv hm
    rcases (by simpa using hm : v = a ∨ v = b) with rfl | rfl
    · exact ha (Finset.mem_of_mem_erase hv)
    · exact hb (Finset.mem_of_mem_erase hv)
  have mark_lam (s : Side) (hs : s ∈ marks) (u : Side) (hu : u ∈ marks) :
      Disjoint s u ∨ s ⊆ u ∨ u ⊆ s := by
    rcases (by simpa [marks] using hs : s = {a,b} ∨ s = {a} ∨ s = {b}) with rfl | rfl | rfl <;>
      rcases (by simpa [marks] using hu : u = {a,b} ∨ u = {a} ∨ u = {b}) with rfl | rfl | rfl <;>
      simp [hab, Ne.symm hab]
  have base_bound (s : Side) (hs : s ∈ combined) : s.Nonempty ∧ s ⊆ y.erase z := by
    rw [root]
    rcases Finset.mem_union.mp hs with hs | hs
    · exact ⟨(ht.2.2.1 s hs).1, (ht.2.2.1 s hs).2.trans Finset.subset_union_left⟩
    · exact ⟨(bounds_marks s hs).1, (bounds_marks s hs).2.trans Finset.subset_union_right⟩
  have base_lam (s : Side) (hs : s ∈ combined) (u : Side) (hu : u ∈ combined) :
      Disjoint s u ∨ s ⊆ u ∨ u ⊆ s := by
    rcases Finset.mem_union.mp hs with hs | hs <;> rcases Finset.mem_union.mp hu with hu | hu
    · exact ht.2.2.2.2.1 s hs u hu
    · exact Or.inl (old_marks.mono (ht.2.2.1 s hs).2 (bounds_marks u hu).2)
    · exact Or.inl (old_marks.symm.mono (bounds_marks s hs).2 (ht.2.2.1 u hu).2)
    · exact mark_lam s hs u hu
  refine ⟨r, ?_, Finset.subset_union_left.trans (Finset.subset_insert _ _), ?_⟩
  · apply topology_core (by simp [y, ht.1]) (Finset.mem_insert_self _ _)
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨⟨a, by rw [root]; simp⟩, subset_rfl⟩
      · exact base_bound s hs
    · intro t hty
      rw [root] at hty
      apply Finset.mem_insert_of_mem
      rcases Finset.mem_union.mp hty with hx | hm
      · exact Finset.mem_union_left _ (ht.2.2.2.1 t hx)
      · rcases (by simpa using hm : t = a ∨ t = b) with rfl | rfl
        · exact Finset.mem_union_right _ (by simp [marks])
        · exact Finset.mem_union_right _ (by simp [marks])
    · intro s hs u hu
      rcases Finset.mem_insert.mp hs with hs | hs <;> rcases Finset.mem_insert.mp hu with hu | hu
      · exact Or.inr (Or.inl (hs.trans hu.symm ▸ subset_rfl))
      · exact Or.inr (Or.inr (hs.symm ▸ (base_bound u hu).2))
      · exact Or.inr (Or.inl (hu.symm ▸ (base_bound s hs).2))
      · exact base_lam s hs u hu
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [marks]))

private theorem marker_forces {x : Side} {z a b : ℕ} {h : Hierarchy}
    (hz : z ∈ x) (ha : a ∉ x) (hb : b ∉ x)
    (ht : topology (insert a (insert b x)) z h)
    (hr : ∀ q ∈ marker x z a b, realizes h q) : {a,b} ∈ h := by
  let containing := h.filter fun s => a ∈ s ∧ b ∈ s
  have haz : a ≠ z := fun he => ha (he.symm ▸ hz)
  have hbz : b ≠ z := fun he => hb (he.symm ▸ hz)
  have hnonempty : containing.Nonempty := ⟨_, Finset.mem_filter.mpr
    ⟨ht.2.1, by simp [haz], by simp [hbz]⟩⟩
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image containing Finset.card hnonempty
  obtain ⟨hch, hca, hcb⟩ := Finset.mem_filter.mp hc
  have exclude (v : ℕ) (hv : v ∈ x.erase z) : v ∉ c := by
    have hrule : (({a,b} : Side), ({z,v} : Side)) ∈ marker x z a b :=
      Finset.mem_image.mpr ⟨v, hv, rfl⟩
    obtain ⟨s, hs, hspos | hsneg⟩ := hr _ hrule
    · change s ∩ (({a,b} : Side) ∪ {z,v}) = {a,b} at hspos
      have as' : a ∈ s ∩ (({a,b} : Side) ∪ {z,v}) := by rw [hspos]; simp
      have bs' : b ∈ s ∩ (({a,b} : Side) ∪ {z,v}) := by rw [hspos]; simp
      have hsa := (Finset.mem_inter.mp as').1
      have hsb := (Finset.mem_inter.mp bs').1
      have hcs : c ⊆ s := by
        rcases ht.2.2.2.2.1 c hch s hs with hd | hcs | hsc
        · exact False.elim (Finset.disjoint_left.mp hd hca hsa)
        · exact hcs
        · by_contra hn
          have hne : s ≠ c := fun he => hn (he ▸ subset_rfl)
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsc, hne⟩)
          exact (not_lt_of_ge (hmin s (Finset.mem_filter.mpr ⟨hs, hsa, hsb⟩))) hlt
      intro hvc
      have hvq : v ∈ (({a,b} : Side) ∪ {z,v}) := by simp
      have hvi := Finset.mem_inter.mpr ⟨hcs hvc, hvq⟩
      rw [hspos] at hvi
      rcases (by simpa using hvi : v = a ∨ v = b) with rfl | rfl
      · exact ha (Finset.mem_of_mem_erase hv)
      · exact hb (Finset.mem_of_mem_erase hv)
    · change s ∩ (({a,b} : Side) ∪ {z,v}) = {z,v} at hsneg
      have zs' : z ∈ s ∩ (({a,b} : Side) ∪ {z,v}) := by rw [hsneg]; simp
      have hzs := (Finset.mem_inter.mp zs').1
      exact False.elim (Finset.notMem_erase _ _ ((ht.2.2.1 s hs).2 hzs))
  have he : c = {a,b} := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨hvz, hvy⟩ := Finset.mem_erase.mp ((ht.2.2.1 c hch).2 hv)
      rcases Finset.mem_insert.mp hvy with rfl | h
      · simp
      rcases Finset.mem_insert.mp h with rfl | h
      · simp
      · exact False.elim (exclude v (Finset.mem_erase.mpr ⟨hvz, h⟩) hv)
    · intro v hv
      rcases (by simpa using hv : v = a ∨ v = b) with rfl | rfl
      · exact hca
      · exact hcb
  simpa [he] using hch

theorem marker_reduction (x : Side) (z a b : ℕ) (qs : Finset Split) (mode : Bool)
    (hx : 4 ≤ x.card) (hz : z ∈ x) (ha : a ∉ x) (hb : b ∉ x) (hab : a ≠ b)
    (hq : ruleInput x qs) :
    let old := parentsForRules x z qs mode
    let new := parentsForRules (insert a (insert b x)) z (qs ∪ marker x z a b) mode
    (old.Nonempty ↔ new.Nonempty) ∧ support new {a,b} = new.card := by
  dsimp
  have hs : x ⊆ insert a (insert b x) :=
    (Finset.subset_insert b x).trans (Finset.subset_insert a (insert b x))
  have hn : (x.erase z).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hz]
    omega
  constructor
  · constructor
    · rintro ⟨h, hh⟩
      obtain ⟨ht, _, hr⟩ := parentForRules_mem.mp hh
      obtain ⟨r, ht', hrsub, hmarker⟩ := attach_cherry ht ha hb hab
      obtain ⟨s, hsub, htop, hbin⟩ := binary_refinement ht'
      refine ⟨s, parentForRules_mem.mpr ⟨htop, fun _ => hbin, fun q hq' => ?_⟩⟩
      rcases Finset.mem_union.mp hq' with hq' | hq'
      · exact realizes_mono (hrsub.trans hsub) (hr q hq')
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq'
        refine ⟨{a,b}, hsub hmarker, Or.inl ?_⟩
        exact Finset.inter_eq_left.mpr Finset.subset_union_left
    · rintro ⟨h, hh⟩
      obtain ⟨ht, _, hr⟩ := parentForRules_mem.mp hh
      obtain ⟨r, hsub, htop, hbin⟩ := binary_refinement (restrict_topology ht hz hs hn)
      refine ⟨r, parentForRules_mem.mpr ⟨htop, fun _ => hbin, fun q hq' => ?_⟩⟩
      obtain ⟨h₁, h₂, _, hqsub⟩ := hq q hq'
      exact realizes_mono hsub (restrict_realizes ht hqsub (Finset.card_pos.mp (by omega))
        (Finset.card_pos.mp (by omega)) (hr q (Finset.mem_union_left _ hq')))
  · apply support_eq_card.mpr
    intro h hh
    obtain ⟨ht, _, hr⟩ := parentForRules_mem.mp hh
    exact marker_forces hz ha hb ht (fun q hq' => hr q (Finset.mem_union_right _ hq'))

theorem marker_consensus (x : Side) (z a b : ℕ) (qs : Finset Split) (mode : Bool)
    (hx : 4 ≤ x.card) (hz : z ∈ x) (ha : a ∉ x) (hb : b ∉ x) (hab : a ≠ b)
    (hq : ruleInput x qs) :
    let old := parentsForRules x z qs mode
    let new := parentsForRules (insert a (insert b x)) z (qs ∪ marker x z a b) mode
    (old.Nonempty ↔ 0 < new.card ∧ support new {a,b} = new.card) ∧
    (old.Nonempty ↔ new.card < 2 * support new {a,b}) := by
  have hm := marker_reduction x z a b qs mode hx hz ha hb hab hq
  dsimp at hm ⊢
  rw [hm.1, hm.2, ← Finset.card_pos]
  omega

theorem uniqueness_strict (x : Side) (o : ℕ) (qs : Finset Split) (t : Hierarchy) (mode : Bool)
    (_hx : 4 ≤ x.card) (_hq : ruleInput x qs) (ht : t ∈ parentsForRules x o qs true) :
    (strictSystem (parentsForRules x o qs mode) t = t) ↔
      parentsForRules x o qs true = {t} := by
  obtain ⟨htop, hbinary, hqs⟩ := parentForRules_mem.mp ht
  constructor
  · intro hstrict
    have only (h : Hierarchy) (hh : h ∈ parentsForRules x o qs true) : h = t := by
      obtain ⟨hhTop, hhBin, hhQs⟩ := parentForRules_mem.mp hh
      have hhMode : h ∈ parentsForRules x o qs mode :=
        parentForRules_mem.mpr ⟨hhTop, fun _ => hhBin rfl, hhQs⟩
      have hth : t ⊆ h := by
        intro s hs
        have hs' : s ∈ strictSystem (parentsForRules x o qs mode) t := hstrict.symm ▸ hs
        exact support_eq_card.mp (Finset.mem_filter.mp hs').2 h hhMode
      apply Finset.Subset.antisymm _ hth
      intro s hs
      obtain ⟨hse, hsb⟩ := hhTop.2.2.1 s hs
      exact binary_compatible htop (hbinary rfl) hse hsb
        (fun a ha => hhTop.2.2.2.2.1 s hs a (hth ha))
    ext h
    exact ⟨fun hh => Finset.mem_singleton.mpr (only h hh), fun hh => Finset.mem_singleton.mp hh ▸ ht⟩
  · intro hu
    have same (h : Hierarchy) (hh : h ∈ parentsForRules x o qs mode) : h = t := by
      obtain ⟨hhTop, _, hhQs⟩ := parentForRules_mem.mp hh
      have same_refinement (r : Hierarchy) (hr : h ⊆ r) (hrTop : topology x o r) (hrBin : binary r) : r = t := by
        have hmem : r ∈ parentsForRules x o qs true :=
          parentForRules_mem.mpr ⟨hrTop, fun _ => hrBin, fun q hq => realizes_mono hr (hhQs q hq)⟩
        exact Finset.mem_singleton.mp (hu ▸ hmem)
      by_cases hbin : binary h
      · exact same_refinement h subset_rfl hhTop hbin
      · obtain ⟨a, b, ha, hb, haTop, hbTop, haBin, hbBin, hne⟩ := distinct_binary_refinements hhTop hbin
        exact False.elim (hne ((same_refinement a ha haTop haBin).trans
          (same_refinement b hb hbTop hbBin).symm))
    unfold strictSystem
    rw [Finset.filter_true_of_mem]
    intro s hs
    exact support_eq_card.mpr (fun h hh => (same h hh).symm ▸ hs)

end ParentCounts
