module
public import ParentCounts.Defs

/-! Laminar hierarchies, vertex directions, and the local display criterion. -/

public noncomputable section
namespace ParentCounts
open Finset
attribute [local instance] Classical.propDecidable

theorem part_covering {s u : Side} {h : Hierarchy} (hu : u ∈ h) (hus : u ⊂ s) :
    ∃ a ∈ parts s h, u ⊆ a := by
  let candidates := h.filter fun a => u ⊆ a ∧ a ⊂ s
  have exists_candidate : candidates.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, subset_rfl, hus⟩⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image candidates Finset.card exists_candidate
  obtain ⟨hah, hua, has⟩ := Finset.mem_filter.mp ha
  refine ⟨a, Finset.mem_filter.mpr ⟨hah, has, ?_⟩, hua⟩
  rintro ⟨b, bh, hab, hbs⟩
  exact (not_lt_of_ge (hmax b (Finset.mem_filter.mpr
    ⟨bh, hua.trans (Finset.ssubset_iff_subset_ne.mp hab).1, hbs⟩))) (Finset.card_lt_card hab)

theorem parts_partition {s : Side} {h : Hierarchy}
    (hsize : 1 < s.card)
    (single : ∀ t ∈ s, {t} ∈ h)
    (nonempty : ∀ a ∈ h, a.Nonempty)
    (laminar : ∀ a ∈ h, ∀ b ∈ h, Disjoint a b ∨ a ⊆ b ∨ b ⊆ a) :
    partitions s (parts s h) := by
  have covered : (parts s h).biUnion id = s := by
    ext t
    constructor
    · intro ht
      obtain ⟨a, ha, hta⟩ := Finset.mem_biUnion.mp ht
      exact (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp ha).2.1).1 hta
    · intro ht
      have lt : {t} ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨by simpa using ht, ?_⟩
        intro he
        simp [← he] at hsize
      obtain ⟨a, ha, hta⟩ := part_covering (single t ht) lt
      exact Finset.mem_biUnion.mpr ⟨a, ha, hta (by simp)⟩
  have positive : (parts s h).Nonempty := by
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    rw [← covered] at ht
    obtain ⟨a, ha, _⟩ := Finset.mem_biUnion.mp ht
    exact ⟨a, ha⟩
  refine ⟨?_, ?_, covered, ?_⟩
  · by_contra hn
    have he : (parts s h).card = 1 := by have := positive.card_pos; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp he
    have hass := (Finset.mem_filter.mp (by simp [ha] : a ∈ parts s h)).2.1
    have hEq : a = s := by simpa [ha] using covered
    exact (Finset.ssubset_iff_subset_ne.mp hass).2 hEq
  · intro hzero
    exact Finset.not_nonempty_empty (nonempty _ (Finset.mem_filter.mp hzero).1)
  · intro a ha b hb hab
    obtain ⟨hah, has, hmaxa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbh, hbs, hmaxb⟩ := Finset.mem_filter.mp hb
    rcases laminar a hah b hbh with h | h | h
    · exact h
    · exact False.elim (hmaxa ⟨b, hbh, Finset.ssubset_iff_subset_ne.mpr ⟨h, hab⟩, hbs⟩)
    · exact False.elim (hmaxb ⟨a, hah, Finset.ssubset_iff_subset_ne.mpr ⟨h, hab.symm⟩, has⟩)

theorem topology_core {x : Side} {o : ℕ} {h : Hierarchy}
    (ho : o ∈ x) (hroot : x.erase o ∈ h)
    (hbound : ∀ s ∈ h, s.Nonempty ∧ s ⊆ x.erase o)
    (hleaf : ∀ t ∈ x.erase o, {t} ∈ h)
    (hlam : ∀ s ∈ h, ∀ u ∈ h, Disjoint s u ∨ s ⊆ u ∨ u ⊆ s) :
    topology x o h := by
  refine ⟨ho, hroot, hbound, hleaf, hlam, fun s hs hsize => ?_⟩
  exact parts_partition hsize (fun t ht' => hleaf t ((hbound s hs).2 ht'))
    (fun a ha => (hbound a ha).1) hlam

@[expose] def atClade (h : Hierarchy) (s : Side) : Hierarchy :=
  h.filter (· ⊆ s)

theorem parts_atClade {h : Hierarchy} {s t : Side} (hsub : t ⊆ s) :
    parts t (atClade h s) = parts t h := by
  ext a
  simp only [parts, atClade, Finset.mem_filter]
  constructor
  · rintro ⟨⟨ha, _⟩, has, hm⟩
    refine ⟨ha, has, ?_⟩
    rintro ⟨b, hb, hab, hbt⟩
    exact hm ⟨b, ⟨hb, (Finset.ssubset_iff_subset_ne.mp hbt).1.trans hsub⟩, hab, hbt⟩
  · rintro ⟨ha, hat, hm⟩
    refine ⟨⟨ha, (Finset.ssubset_iff_subset_ne.mp hat).1.trans hsub⟩, hat, ?_⟩
    rintro ⟨b, ⟨hb, _⟩, hab, hbt⟩
    exact hm ⟨b, hb, hab, hbt⟩

theorem erase_fresh_insert {o : ℕ} {s : Side} (ho : o ∉ s) :
    (insert o s).erase o = s := by
  ext t
  simp only [Finset.mem_erase, Finset.mem_insert]
  exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne, fun h => ⟨fun he => ho (he ▸ h), Or.inr h⟩⟩

theorem topology_atClade {x : Side} {o : ℕ} {h : Hierarchy} {s : Side}
    (ht : topology x o h) (hs : s ∈ h) : topology (insert o s) o (atClade h s) := by
  have hsub := (ht.2.2.1 s hs).2
  have ho : o ∉ s := fun hh => Finset.notMem_erase _ _ (hsub hh)
  apply topology_core (Finset.mem_insert_self _ _)
  · rw [erase_fresh_insert ho]
    exact Finset.mem_filter.mpr ⟨hs, subset_rfl⟩
  · intro t ht'
    obtain ⟨hth, hts⟩ := Finset.mem_filter.mp ht'
    rw [erase_fresh_insert ho]
    exact ⟨(ht.2.2.1 t hth).1, hts⟩
  · intro t ht'
    rw [erase_fresh_insert ho] at ht'
    exact Finset.mem_filter.mpr ⟨ht.2.2.2.1 t (hsub ht'), Finset.singleton_subset_iff.mpr ht'⟩
  · intro a ha b hb
    exact ht.2.2.2.2.1 a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1

theorem binary_atClade {h : Hierarchy} {s : Side} (hb : binary h) :
    binary (atClade h s) := by
  intro a ha hs
  obtain ⟨hah, hsub⟩ := Finset.mem_filter.mp ha
  rw [parts_atClade hsub]
  exact hb a hah hs

theorem root_decomposition {x : Side} {o : ℕ} {h : Hierarchy} (ht : topology x o h) :
    h = insert (x.erase o) ((parts (x.erase o) h).biUnion (atClade h)) := by
  ext s
  constructor
  · intro hs
    by_cases he : s = x.erase o
    · exact Finset.mem_insert.mpr (Or.inl he)
    · obtain ⟨c, hc, hsc⟩ := part_covering hs
        (Finset.ssubset_iff_subset_ne.mpr ⟨(ht.2.2.1 s hs).2, he⟩)
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hs, hsc⟩⟩)
  · intro hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ht.2.1
    · obtain ⟨a, _, hsa⟩ := Finset.mem_biUnion.mp hs
      exact (Finset.mem_filter.mp hsa).1

theorem partition_member {s a : Side} {c : Hierarchy}
    (hp : partitions s c) (ha : a ∈ c) : a.Nonempty ∧ a ⊂ s := by
  have hne : a ≠ ∅ := fun he => hp.2.1 (he ▸ ha)
  have hsub (b : Side) (hb : b ∈ c) : b ⊆ s := by
    intro t ht
    exact hp.2.2.1 ▸ Finset.mem_biUnion.mpr ⟨b, hb, ht⟩
  refine ⟨Finset.ne_empty_iff_nonempty.mp hne,
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub a ha, ?_⟩⟩
  intro he
  have hh : 0 < (c.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    have := hp.1
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hh
  obtain ⟨hba, hbc⟩ := Finset.mem_erase.mp hb
  have hbne : b.Nonempty := Finset.ne_empty_iff_nonempty.mp (fun he => hp.2.1 (he ▸ hbc))
  obtain ⟨t, htb⟩ := hbne
  have hta : t ∈ a := he.symm ▸ hsub b hbc htb
  exact Finset.disjoint_left.mp (hp.2.2.2 a ha b hbc hba.symm) hta htb

@[expose] def glue (s : Side) (c : Hierarchy) (children : c → Hierarchy) : Hierarchy :=
  insert s (c.attach.biUnion children)

theorem mem_glue {s t : Side} {c : Hierarchy} {children : c → Hierarchy} :
    t ∈ glue s c children ↔ t = s ∨ ∃ a : c, t ∈ children a := by
  change t ∈ insert s (c.attach.biUnion children) ↔ _
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and]

theorem glue_topology {s : Side} {o : ℕ} {c : Hierarchy} {children : c → Hierarchy}
    (ho : o ∉ s) (hp : partitions s c)
    (hc : ∀ a : c, topology (insert o a.val) o (children a)) :
    topology (insert o s) o (glue s c children) := by
  have noAnchor (a : c) : o ∉ a.val := fun hm =>
    ho ((Finset.ssubset_iff_subset_ne.mp (partition_member hp a.property).2).1 hm)
  have bound_child (a : c) (t : Side) (ht : t ∈ children a) : t.Nonempty ∧ t ⊆ a.val := by
    simpa only [erase_fresh_insert (noAnchor a)] using (hc a).2.2.1 t ht
  have bound (t : Side) (ht : t ∈ glue s c children) : t.Nonempty ∧ t ⊆ s := by
    rcases mem_glue.mp ht with rfl | ⟨a, hta⟩
    · have hcard := hp.1
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < c.card)
      have hmember := partition_member hp ha
      exact ⟨hmember.1.mono (Finset.ssubset_iff_subset_ne.mp hmember.2).1, subset_rfl⟩
    · exact ⟨(bound_child a t hta).1, (bound_child a t hta).2.trans
        (Finset.ssubset_iff_subset_ne.mp (partition_member hp a.property).2).1⟩
  apply topology_core (Finset.mem_insert_self _ _)
  · rw [erase_fresh_insert ho]
    exact mem_glue.mpr (Or.inl rfl)
  · simpa only [erase_fresh_insert ho] using bound
  · intro t ht
    rw [erase_fresh_insert ho, ← hp.2.2.1] at ht
    obtain ⟨a, ha, hta⟩ := Finset.mem_biUnion.mp ht
    let u : c := ⟨a, ha⟩
    have hleaf : {t} ∈ children u := (hc u).2.2.2.1 _ (by rwa [erase_fresh_insert (noAnchor u)])
    exact mem_glue.mpr (Or.inr ⟨u, hleaf⟩)
  · intro a ha b hb
    rcases mem_glue.mp ha with ha' | ⟨u, hu⟩
    · exact Or.inr (Or.inr (ha'.symm ▸ (bound b hb).2))
    · rcases mem_glue.mp hb with hb' | ⟨v, hv⟩
      · exact Or.inr (Or.inl (hb'.symm ▸ (bound a ha).2))
      · by_cases he : u = v
        · subst v
          exact (hc u).2.2.2.2.1 a hu b hv
        · have hne : u.val ≠ v.val := fun hEq => he (Subtype.ext hEq)
          exact Or.inl ((hp.2.2.2 u.val u.property v.val v.property hne).mono
            (bound_child u a hu).2 (bound_child v b hv).2)

theorem atClade_glue {s : Side} {o : ℕ} {c : Hierarchy} {children : c → Hierarchy}
    (ho : o ∉ s) (hp : partitions s c)
    (hc : ∀ a : c, topology (insert o a.val) o (children a)) (a : c) :
    atClade (glue s c children) a.val = children a := by
  have strict := (partition_member hp a.property).2
  have noAnchor (b : c) : o ∉ b.val := fun hm =>
    ho ((Finset.ssubset_iff_subset_ne.mp (partition_member hp b.property).2).1 hm)
  have bounds (b : c) (t : Side) (ht : t ∈ children b) : t.Nonempty ∧ t ⊆ b.val := by
    simpa only [erase_fresh_insert (noAnchor b)] using (hc b).2.2.1 t ht
  ext t
  rw [atClade, Finset.mem_filter, mem_glue]
  constructor
  · rintro ⟨rfl | ⟨b, hb⟩, hsub⟩
    · exact False.elim ((Finset.ssubset_iff_subset_ne.mp strict).2
        (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp strict).1 hsub))
    · by_cases he : b = a
      · exact he ▸ hb
      · have hne : b.val ≠ a.val := fun he' => he (Subtype.ext he')
        obtain ⟨v, hv⟩ := (bounds b t hb).1
        exact False.elim (Finset.disjoint_left.mp (hp.2.2.2 b.val b.property a.val a.property hne)
          ((bounds b t hb).2 hv) (hsub hv))
  · intro ht
    exact ⟨Or.inr ⟨a, ht⟩, (bounds a t ht).2⟩

theorem parts_glue {s : Side} {o : ℕ} {c : Hierarchy} {children : c → Hierarchy}
    (ho : o ∉ s) (hp : partitions s c)
    (hc : ∀ a : c, topology (insert o a.val) o (children a)) :
    parts s (glue s c children) = c := by
  have noAnchor (a : c) : o ∉ a.val := fun hm =>
    ho ((Finset.ssubset_iff_subset_ne.mp (partition_member hp a.property).2).1 hm)
  have childIn (a : c) : a.val ∈ children a := by
    simpa only [erase_fresh_insert (noAnchor a)] using (hc a).2.1
  have below (a : c) (t : Side) (ht : t ∈ children a) : t ⊆ a.val := by
    simpa only [erase_fresh_insert (noAnchor a)] using ((hc a).2.2.1 t ht).2
  ext t
  rw [parts, Finset.mem_filter]
  constructor
  · rintro ⟨ht, hstrict, hmax⟩
    rcases mem_glue.mp ht with he | ⟨a, ha⟩
    · exact False.elim ((Finset.ssubset_iff_subset_ne.mp hstrict).2 he)
    · have hsub := below a t ha
      by_cases he : t = a.val
      · exact he.symm ▸ a.property
      · exact False.elim (hmax ⟨a.val, mem_glue.mpr (Or.inr ⟨a, childIn a⟩),
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, he⟩, (partition_member hp a.property).2⟩)
  · intro ht
    let a : c := ⟨t, ht⟩
    refine ⟨mem_glue.mpr (Or.inr ⟨a, childIn a⟩), (partition_member hp ht).2, ?_⟩
    rintro ⟨b, hb, htb, hbs⟩
    rcases mem_glue.mp hb with he | ⟨v, hv⟩
    · exact (Finset.ssubset_iff_subset_ne.mp hbs).2 he
    · have hsub := (Finset.ssubset_iff_subset_ne.mp htb).1.trans (below v b hv)
      by_cases he : t = v.val
      · exact (Finset.ssubset_iff_subset_ne.mp htb).2 (Finset.Subset.antisymm
          (Finset.ssubset_iff_subset_ne.mp htb).1 (he.symm ▸ below v b hv))
      · obtain ⟨z, hz⟩ := (partition_member hp ht).1
        exact Finset.disjoint_left.mp (hp.2.2.2 t ht v.val v.property he) hz (hsub hz)

private def vertexCompatible (c : Hierarchy) (r : Split) : Prop :=
  (∃ a ∈ c, r.1 ⊆ a) ∨ ∃ b ∈ c, r.2 ⊆ b

private theorem realized_from_side {h : Hierarchy} {s a b : Side} (hs : s ∈ h)
    (ha : a ⊆ s) (hb : Disjoint s b) : realizes h (a,b) := by
  refine ⟨s, hs, Or.inl ?_⟩
  change s ∩ (a ∪ b) = a
  ext t
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨ht, hat | hbt⟩
    · exact hat
    · exact False.elim (Finset.disjoint_left.mp hb ht hbt)
  · exact fun ht => ⟨ha ht, Or.inl ht⟩

private theorem realized_swap {h : Hierarchy} {a b : Side} :
    realizes h (a,b) ↔ realizes h (b,a) := by
  unfold realizes
  simp only [Prod.fst, Prod.snd]
  rw [Finset.union_comm b a]
  exact exists_congr (fun _ => and_congr_right (fun _ => or_comm))

private theorem minimal_covering_clade {x a : Side} {o : ℕ} {h : Hierarchy}
    (ht : topology x o h) (ha : a ⊆ x.erase o) :
    ∃ s ∈ h, a ⊆ s ∧ ∀ t ∈ h, a ⊆ t → s.card ≤ t.card := by
  let candidates := h.filter (a ⊆ ·)
  have hm : candidates.Nonempty := ⟨x.erase o, Finset.mem_filter.mpr ⟨ht.2.1, ha⟩⟩
  obtain ⟨s, hs, hsmall⟩ := Finset.exists_min_image candidates Finset.card hm
  obtain ⟨hsh, hsa⟩ := Finset.mem_filter.mp hs
  exact ⟨s, hsh, hsa, fun t ht' hta => hsmall t (Finset.mem_filter.mpr ⟨ht', hta⟩)⟩

private theorem local_compat_of_realized {x a b : Side} {o : ℕ} {h : Hierarchy}
    (ht : topology x o h) (hab : Disjoint a b) (hx : a ∪ b ⊆ x) (hr : realizes h (a,b)) :
    ∀ t ∈ h, vertexCompatible (atVertex x t h) (a,b) := by
  have orient {p q s : Side} (hs : s ∈ h) (hpq : p ∪ q ⊆ x)
      (hp : p ⊆ s) (hq : Disjoint s q) (t : Side) (htt : t ∈ h) :
      vertexCompatible (atVertex x t h) (p,q) := by
    have outside : Disjoint t q → q ⊆ x \ t :=
      fun hd v hv => Finset.mem_sdiff.mpr ⟨hpq (Finset.mem_union_right _ hv),
        fun hvt => Finset.disjoint_left.mp hd hvt hv⟩
    rcases ht.2.2.2.2.1 s hs t htt with hds | hst | hts
    · exact Or.inl ⟨x \ t, Finset.mem_insert_self _ _, fun v hv =>
        Finset.mem_sdiff.mpr ⟨hpq (Finset.mem_union_left _ hv),
          fun hvt => Finset.disjoint_left.mp hds (hp hv) hvt⟩⟩
    · by_cases he : s = t
      · subst t
        exact Or.inr ⟨x \ s, Finset.mem_insert_self _ _, outside hq⟩
      · obtain ⟨u, hu, hsu⟩ := part_covering hs (Finset.ssubset_iff_subset_ne.mpr ⟨hst, he⟩)
        exact Or.inl ⟨u, Finset.mem_insert_of_mem hu, hp.trans hsu⟩
    · exact Or.inr ⟨x \ t, Finset.mem_insert_self _ _, outside (hq.mono_left hts)⟩
  intro t htt
  obtain ⟨s, hs, he | he⟩ := hr
  · change s ∩ (a ∪ b) = a at he
    have ha : a ⊆ s := fun u hu => (Finset.mem_inter.mp (he.symm ▸ hu)).1
    have hb : Disjoint s b := by
      apply Finset.disjoint_left.mpr
      intro u hus hub
      have hmem : u ∈ s ∩ (a ∪ b) := Finset.mem_inter.mpr ⟨hus, Finset.mem_union_right _ hub⟩
      rw [he] at hmem
      exact Finset.disjoint_left.mp hab hmem hub
    exact orient hs hx ha hb t htt
  · change s ∩ (a ∪ b) = b at he
    have hb : b ⊆ s := fun u hu => (Finset.mem_inter.mp (he.symm ▸ hu)).1
    have ha : Disjoint s a := by
      apply Finset.disjoint_left.mpr
      intro u hus hua
      have hmem : u ∈ s ∩ (a ∪ b) := Finset.mem_inter.mpr ⟨hus, Finset.mem_union_left _ hua⟩
      rw [he] at hmem
      exact Finset.disjoint_left.mp hab hua hmem
    exact (or_comm.mp (orient hs (by simpa [Finset.union_comm] using hx) hb ha t htt))

private theorem realizes_of_local_compat {x a b : Side} {o : ℕ} {h : Hierarchy}
    (ht : topology x o h) (ha : 1 < a.card) (hb : 1 < b.card)
    (hab : Disjoint a b) (hx : a ∪ b ⊆ x)
    (all : ∀ t ∈ h, 1 < t.card → vertexCompatible (atVertex x t h) (a,b)) :
    realizes h (a,b) := by
  have oriented {p q : Side} (hp : 1 < p.card) (hq : 1 < q.card) (hpo : o ∉ p)
      (hpq : p ∪ q ⊆ x)
      (loc : ∀ t ∈ h, 1 < t.card → vertexCompatible (atVertex x t h) (p,q)) :
      realizes h (p,q) := by
    have hproot : p ⊆ x.erase o := fun t ht' =>
      Finset.mem_erase.mpr ⟨fun he => hpo (he ▸ ht'), hpq (Finset.mem_union_left _ ht')⟩
    obtain ⟨s, hs, hps, minimal⟩ := minimal_covering_clade ht hproot
    have hsCard : 1 < s.card := hp.trans_le (Finset.card_le_card hps)
    have excludes (p s : Side) (hCard : 0 < p.card) (hps : p ⊆ s)
        (minimal : ∀ t ∈ h, p ⊆ t → s.card ≤ t.card) :
        ¬ ∃ d ∈ atVertex x s h, p ⊆ d := by
      rintro ⟨d, hd, hpd⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp hCard
        exact (Finset.mem_sdiff.mp (hpd hw)).2 (hps hw)
      · obtain ⟨hdh, hds, _⟩ := Finset.mem_filter.mp hd
        exact (not_lt_of_ge (minimal d hdh hpd)) (Finset.card_lt_card hds)
    obtain ⟨d, hd, hqd⟩ := (loc s hs hsCard).resolve_left (excludes p s (by omega) hps minimal)
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact realized_from_side hs hps
        (Finset.disjoint_left.mpr (fun _ hts htq => (Finset.mem_sdiff.mp (hqd htq)).2 hts))
    · obtain ⟨hdh, hds, _⟩ := Finset.mem_filter.mp hd
      have hqroot := hqd.trans ((ht.2.2.1 d hdh).2)
      obtain ⟨t, ht', hqt, minQ⟩ := minimal_covering_clade ht hqroot
      have htd : t ⊆ d := by
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < q.card)
        rcases ht.2.2.2.2.1 t ht' d hdh with hd | hi | hi
        · exact False.elim (Finset.disjoint_left.mp hd (hqt hz) (hqd hz))
        · exact hi
        · exact (Finset.eq_of_subset_of_card_le hi (minQ d hdh hqd)).ge
      have htCard := hq.trans_le (Finset.card_le_card hqt)
      obtain ⟨e, he, hpe⟩ := (loc t ht' htCard).resolve_right (excludes q t (by omega) hqt minQ)
      rcases Finset.mem_insert.mp he with rfl | he
      · exact realized_swap.mpr (realized_from_side ht' hqt
          (Finset.disjoint_left.mpr (fun _ htt htp => (Finset.mem_sdiff.mp (hpe htp)).2 htt)))
      · have het := (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp he).2.1).1
        exact False.elim ((not_lt_of_ge (minimal d hdh (hpe.trans (het.trans htd))))
          (Finset.card_lt_card hds))
  by_cases h : o ∈ a
  · have hn : o ∉ b := fun hb => Finset.disjoint_left.mp hab h hb
    apply realized_swap.mpr
    exact oriented hb ha hn (by simpa [Finset.union_comm] using hx)
      (fun s hs ht => or_comm.mp (all s hs ht))
  · exact oriented ha hb h hx all

theorem mem_projection {h : Hierarchy} {y s : Side} :
    s ∈ projection h y ↔ s.Nonempty ∧ ∃ a ∈ h, a ∩ y = s := by
  rw [projection, Finset.mem_erase, Finset.nonempty_iff_ne_empty]
  exact and_congr_right (fun _ => Finset.mem_image)

@[expose] def directionPartition (x : Side) (r : Hierarchy) : Prop :=
  (∀ a ∈ r, a.Nonempty) ∧ r.biUnion id = x ∧
    ∀ a ∈ r, ∀ b ∈ r, a ≠ b → Disjoint a b

theorem direction_subset {x a : Side} {r : Hierarchy}
    (hp : directionPartition x r) (ha : a ∈ r) : a ⊆ x := by
  intro t ht
  exact hp.2.1 ▸ Finset.mem_biUnion.mpr ⟨a, ha, ht⟩

theorem direction_at {x : Side} {r : Hierarchy} (hp : directionPartition x r)
    (t : ℕ) (ht : t ∈ x) : ∃ d ∈ r, t ∈ d := by
  have h : t ∈ r.biUnion id := hp.2.1.symm ▸ ht
  exact Finset.mem_biUnion.mp h

theorem other_direction_subset {x a b : Side} {r : Hierarchy}
    (hp : directionPartition x r) (ha : a ∈ r) (hb : b ∈ r) (hne : b ≠ a) :
    b ⊆ x \ a := by
  intro t ht
  exact Finset.mem_sdiff.mpr ⟨direction_subset hp hb ht,
    fun hm => Finset.disjoint_left.mp (hp.2.2 b hb a ha hne) ht hm⟩

private theorem atVertex_partition {x s : Side} {o : ℕ} {h : Hierarchy}
    (ht : topology x o h) (hs : s ∈ h) (hsize : 1 < s.card) :
    directionPartition x (atVertex x s h) := by
  have hp := ht.2.2.2.2.2 s hs hsize
  have outside : (x \ s).Nonempty := ⟨o, Finset.mem_sdiff.mpr
    ⟨ht.1, fun hm => Finset.notMem_erase _ _ ((ht.2.2.1 s hs).2 hm)⟩⟩
  have inside a (ha : a ∈ parts s h) : a ⊆ s :=
    (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp ha).2.1).1
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact outside
    · exact (ht.2.2.1 a (Finset.mem_filter.mp ha).1).1
  · unfold atVertex
    rw [Finset.biUnion_insert, hp.2.2.1]
    exact Finset.sdiff_union_of_subset ((ht.2.2.1 s hs).2.trans (Finset.erase_subset _ _))
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact False.elim (hab rfl)
      · exact Finset.disjoint_left.mpr
          (fun _ hv hw => (Finset.mem_sdiff.mp hv).2 (inside b hb hw))
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Finset.disjoint_left.mpr
          (fun _ hv hw => (Finset.mem_sdiff.mp hw).2 (inside a ha hv))
      · exact hp.2.2.2 a ha b hb hab

private theorem restrict_directions {x y : Side} {r : Hierarchy}
    (hp : directionPartition x r) (hy : y ⊆ x) :
    directionPartition y (projection r y) := by
  refine ⟨fun a ha => (mem_projection.mp ha).1, ?_, ?_⟩
  · ext t
    constructor
    · intro ht
      obtain ⟨a, ha, hta⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨_, b, hb, rfl⟩ := mem_projection.mp ha
      exact (Finset.mem_inter.mp hta).2
    · intro ht
      obtain ⟨a, ha, hta⟩ := direction_at hp t (hy ht)
      have hmem := Finset.mem_inter.mpr ⟨hta, ht⟩
      exact Finset.mem_biUnion.mpr ⟨a ∩ y, mem_projection.mpr ⟨⟨t,hmem⟩, a, ha, rfl⟩, hmem⟩
  · intro a ha b hb hne
    obtain ⟨_, a', ha', rfl⟩ := mem_projection.mp ha
    obtain ⟨_, b', hb', rfl⟩ := mem_projection.mp hb
    have hne' : a' ≠ b' := fun he => hne (he ▸ rfl)
    exact (hp.2.2 a' ha' b' hb' hne').mono Finset.inter_subset_left Finset.inter_subset_left

private theorem vertexCompatible_projection {y a b : Side} {r : Hierarchy}
    (ha : a.Nonempty) (hb : b.Nonempty) (hy : a ∪ b ⊆ y) :
    vertexCompatible (projection r y) (a,b) ↔ vertexCompatible r (a,b) := by
  have sides (u : Side) (hn : u.Nonempty) (huy : u ⊆ y) :
      (∃ d ∈ projection r y, u ⊆ d) ↔ ∃ d ∈ r, u ⊆ d := by
    constructor
    · rintro ⟨d, hd, hsub⟩
      obtain ⟨_, c, hc, rfl⟩ := mem_projection.mp hd
      exact ⟨c, hc, hsub.trans Finset.inter_subset_left⟩
    · rintro ⟨d, hd, hsub⟩
      have hh : u ⊆ d ∩ y := Finset.subset_inter hsub huy
      exact ⟨d ∩ y, mem_projection.mpr ⟨hn.mono hh, d, hd, rfl⟩, hh⟩
  exact or_congr (sides a ha (Finset.subset_union_left.trans hy))
    (sides b hb (Finset.subset_union_right.trans hy))

private theorem nonempty_subset_singleton {d : Side} {t : ℕ}
    (h : d.Nonempty) (hsub : d ⊆ {t}) : d = {t} :=
  (Finset.eq_of_subset_of_card_le hsub (by simpa using h.card_pos))

private theorem quartetRows_sound {a b : Side} {r : Hierarchy} (hab : Disjoint a b)
    (hr : r ∈ quartetRows a b) : vertexCompatible r (a,b) := by
  simp only [quartetRows, Finset.mem_insert, Finset.mem_image] at hr
  rcases hr with rfl | rfl | rfl | rfl | ⟨t, ht, rfl⟩
  · exact Or.inl ⟨a ∪ b, Finset.mem_singleton_self _, Finset.subset_union_left⟩
  · exact Or.inl ⟨a, by simp, subset_rfl⟩
  · exact Or.inl ⟨a, by simp, subset_rfl⟩
  · exact Or.inr ⟨b, by simp, subset_rfl⟩
  · by_cases hta : t ∈ a
    · exact Or.inr ⟨(a ∪ b).erase t, by simp, fun v hv => Finset.mem_erase.mpr
        ⟨fun he => Finset.disjoint_left.mp hab hta (he ▸ hv), Finset.mem_union_right _ hv⟩⟩
    · exact Or.inl ⟨(a ∪ b).erase t, by simp, fun v hv => Finset.mem_erase.mpr
        ⟨fun he => hta (he ▸ hv), Finset.mem_union_left _ hv⟩⟩

private theorem quartetRows_symmetric (a b : Side) (r : Hierarchy) :
    r ∈ quartetRows a b ↔ r ∈ quartetRows b a := by
  simp only [quartetRows, Finset.mem_insert, Finset.mem_image, Finset.union_comm b a, Finset.pair_comm b a]
  tauto

private theorem quartetRows_complete {a b : Side} {r : Hierarchy}
    (ha : a.card = 2) (hb : b.card = 2) (hab : Disjoint a b)
    (hp : directionPartition (a ∪ b) r) (hc : vertexCompatible r (a,b)) :
    r ∈ quartetRows a b := by
  have orient {p q : Side} (hq : q.card = 2) (hdj : Disjoint p q)
      (hp : directionPartition (p ∪ q) r) {d : Side} (hd : d ∈ r) (hpd : p ⊆ d) :
      r ∈ quartetRows p q := by
    let y := p ∪ q
    let rest := y \ d
    have hdsub := direction_subset hp hd
    have subq : rest ⊆ q := by
      intro t ht
      obtain ⟨ht, htd⟩ := Finset.mem_sdiff.mp ht
      exact (Finset.mem_union.mp ht).resolve_left (fun htp => htd (hpd htp))
    have hnum := Finset.card_le_card subq
    rw [hq] at hnum
    have nontrivial (z : Side) (hz : z ∈ r) (hz' : z ≠ d) :
        z.Nonempty ∧ z ⊆ rest := ⟨hp.1 z hz, other_direction_subset hp hd hz hz'⟩
    by_cases hzero : rest.card = 0
    · have hempty := Finset.card_eq_zero.mp hzero
      have hdy : d = y := Finset.Subset.antisymm hdsub (by
        intro t ht
        by_contra htd
        have hmem : t ∈ rest := Finset.mem_sdiff.mpr ⟨ht, htd⟩
        simp [hempty] at hmem)
      have hr : r = {y} := by
        ext t
        constructor
        · intro ht
          by_cases he : t = d
          · exact Finset.mem_singleton.mpr (he.trans hdy)
          · have hN := (nontrivial t ht he).1.mono (nontrivial t ht he).2
            rw [hempty] at hN
            exact False.elim (Finset.not_nonempty_empty hN)
        · intro ht
          exact (Finset.mem_singleton.mp ht).symm ▸ (hdy ▸ hd)
      rw [hr]
      exact Finset.mem_insert_self _ _
    · by_cases hone : rest.card = 1
      · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hone
        have hrest : z ∈ rest := by rw [hz]; exact Finset.mem_singleton_self _
        obtain ⟨hzy, hzd⟩ := Finset.mem_sdiff.mp hrest
        have hdy : d = y.erase z := by
          ext t
          constructor
          · intro ht
            exact Finset.mem_erase.mpr ⟨fun he => hzd (he ▸ ht), hdsub ht⟩
          · intro ht
            obtain ⟨htz, hty⟩ := Finset.mem_erase.mp ht
            by_contra htd
            have hmem : t ∈ rest := Finset.mem_sdiff.mpr ⟨hty, htd⟩
            rw [hz] at hmem
            exact htz (Finset.mem_singleton.mp hmem)
        obtain ⟨e, he, hze⟩ := direction_at hp z hzy
        have hed : e ≠ d := fun heq => hzd (heq ▸ hze)
        have singleton (e : Side) (he : e ∈ r) (hed : e ≠ d) : e = {z} :=
          nonempty_subset_singleton (nontrivial e he hed).1 (hz ▸ (nontrivial e he hed).2)
        have hzr : {z} ∈ r := (singleton e he hed) ▸ he
        have hr : r = {{z}, y.erase z} := by
          ext t
          constructor
          · intro ht
            by_cases heq : t = d
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (heq.trans hdy))
            · exact Finset.mem_insert.mpr (Or.inl (singleton t ht heq))
          · intro ht
            rcases Finset.mem_insert.mp ht with rfl | ht
            · exact hzr
            · exact (Finset.mem_singleton.mp ht).symm ▸ (hdy ▸ hd)
        have final : {{z}, y.erase z} ∈ y.image (fun t => ({ {t}, y.erase t } : Hierarchy)) :=
          Finset.mem_image.mpr ⟨z, hzy, rfl⟩
        rw [hr]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem final)))
      · have ht : rest.card = 2 := by omega
        have heq : rest = q := Finset.eq_of_subset_of_card_le subq (by omega)
        have hdp : d = p := Finset.Subset.antisymm (by
          intro t ht'
          refine (Finset.mem_union.mp (hdsub ht')).resolve_right ?_
          intro htq
          have hrest : t ∈ rest := heq.symm ▸ htq
          exact (Finset.mem_sdiff.mp hrest).2 ht') hpd
        have hpr : p ∈ r := hdp ▸ hd
        by_cases hqr : q ∈ r
        · have hr : r = {p,q} := by
            ext t
            constructor
            · intro ht'
              by_cases htp : t = p
              · exact Finset.mem_insert.mpr (Or.inl htp)
              by_cases htq : t = q
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr htq))
              · have htq' : t ⊆ q := heq ▸ (nontrivial t ht' (fun h => htp (h.trans hdp))).2
                obtain ⟨e, he⟩ := hp.1 t ht'
                exact False.elim (Finset.disjoint_left.mp (hp.2.2 t ht' q hqr htq) he (htq' he))
            · intro ht'
              rcases Finset.mem_insert.mp ht' with rfl | ht'
              · exact hpr
              · exact (Finset.mem_singleton.mp ht').symm ▸ hqr
          rw [hr]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · have singleton (t : Side) (ht' : t ∈ r) (htp : t ≠ p) : ∃ z ∈ q, t = {z} := by
            have htq' : t ⊆ q := heq ▸ (nontrivial t ht' (fun h => htp (h.trans hdp))).2
            have hl := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨htq', fun he => hqr (he ▸ ht')⟩)
            have hn := (hp.1 t ht').card_pos
            obtain ⟨z, he⟩ := Finset.card_eq_one.mp (by omega : t.card = 1)
            exact ⟨z, htq' (he.symm ▸ Finset.mem_singleton_self _), he⟩
          have hr : r = insert p (singletons q) := by
            ext t
            constructor
            · intro ht'
              by_cases he : t = p
              · exact Finset.mem_insert.mpr (Or.inl he)
              · obtain ⟨z, hz, he⟩ := singleton t ht' he
                exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, hz, he.symm⟩)
            · intro ht'
              rcases Finset.mem_insert.mp ht' with rfl | ht'
              · exact hpr
              · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht'
                obtain ⟨e, her, hze⟩ := direction_at hp z (Finset.mem_union_right _ hz)
                have hep : e ≠ p := fun he => Finset.disjoint_left.mp hdj (he ▸ hze) hz
                obtain ⟨w, _, he⟩ := singleton e her hep
                have hw : z = w := Finset.mem_singleton.mp (he ▸ hze)
                simpa [he, hw] using her
          rw [hr]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  rcases hc with ⟨d, hd, hs⟩ | ⟨d, hd, hs⟩
  · exact orient hb hab hp hd hs
  · apply (quartetRows_symmetric a b r).mpr
    exact orient ha hab.symm (by simpa only [Finset.union_comm b a] using hp) hd hs

theorem binary_compatible {x : Side} {o : ℕ} {h : Hierarchy} {u : Side}
    (ht : topology x o h) (hb : binary h) (hu : u.Nonempty) (hsub : u ⊆ x.erase o)
    (hcomp : ∀ a ∈ h, Disjoint u a ∨ u ⊆ a ∨ a ⊆ u) : u ∈ h := by
  by_contra hn
  let supers := h.filter (u ⊆ ·)
  have rooted : supers.Nonempty := ⟨x.erase o, Finset.mem_filter.mpr ⟨ht.2.1, hsub⟩⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image supers Finset.card rooted
  obtain ⟨hsh, hus⟩ := Finset.mem_filter.mp hs
  have hstrict : u ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hus, fun he => hn (he ▸ hsh)⟩
  have hslarge : 1 < s.card := by have := Finset.card_lt_card hstrict; have := hu.card_pos; omega
  have hparts := ht.2.2.2.2.2 s hsh hslarge
  have hcard := hb s hsh hslarge
  have inside (a : Side) (ha : a ∈ parts s h) : ¬ u ⊆ a := by
    intro hua
    obtain ⟨hah, has, _⟩ := Finset.mem_filter.mp ha
    obtain hcards := hmin a (Finset.mem_filter.mpr ⟨hah, hua⟩)
    exact (not_lt_of_ge hcards) (Finset.card_lt_card has)
  have hit (t : ℕ) (ht' : t ∈ u) : ∃ a ∈ parts s h, t ∈ a ∧ a ⊆ u := by
    have hmem : t ∈ (parts s h).biUnion id := hparts.2.2.1.symm ▸ hus ht'
    obtain ⟨a, ha, hm⟩ := Finset.mem_biUnion.mp hmem
    rcases hcomp a (Finset.mem_filter.mp ha).1 with hd | hua | hau
    · exact False.elim (Finset.disjoint_left.mp hd ht' hm)
    · exact False.elim (inside a ha hua)
    · exact ⟨a, ha, hm, hau⟩
  obtain ⟨t, ht'⟩ := hu
  obtain ⟨a, ha, _, hau⟩ := hit t ht'
  have missed : ∃ t ∈ u, t ∉ a := by
    by_contra h
    exact inside a ha (fun t ht => not_not.mp (fun hm => h ⟨t, ht, hm⟩))
  obtain ⟨v, hv, hva⟩ := missed
  obtain ⟨b, hbp, hvb, hbu⟩ := hit v hv
  have hne : a ≠ b := fun he => hva (he.symm ▸ hvb)
  have two : ({a, b} : Hierarchy) = parts s h := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases (by simpa using hz : z = a ∨ z = b) with rfl | rfl
      · exact ha
      · exact hbp
    · simp [hcard, hne]
  have back : s ⊆ u := by
    intro v hv
    have hmem : v ∈ (parts s h).biUnion id := hparts.2.2.1.symm ▸ hv
    obtain ⟨z, hz, hvz⟩ := Finset.mem_biUnion.mp hmem
    rw [← two] at hz
    rcases (by simpa using hz : z = a ∨ z = b) with rfl | rfl
    · exact hau hvz
    · exact hbu hvz
  exact (Finset.ssubset_iff_subset_ne.mp hstrict).2 (Finset.Subset.antisymm hus back)

private theorem source_rules {g : Source} (hg : sourceValid g) {r : Split} (hr : r ∈ rules g) :
    r.1 ⊆ g.taxa ∧ r.2 = g.taxa \ r.1 ∧ 1 < r.1.card ∧ 1 < r.2.card := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨haT, h₁, h₂⟩ := Finset.mem_filter.mp ha
  refine ⟨?_, rfl, h₁, h₂⟩
  unfold sourceValid at hg
  split at hg
  · rw [hg.2] at haT
    simp at haT
  · exact (hg.2.2.1 a haT).2.trans (Finset.erase_subset _ _)

private theorem source_rule_union {g : Source} (hg : sourceValid g) {q : Split} (hq : q ∈ rules g) :
    q.1 ∪ q.2 = g.taxa := by
  obtain ⟨hsub, he, _⟩ := source_rules hg hq
  rw [he, Finset.union_sdiff_of_subset hsub]

private theorem source_rule_disjoint {g : Source} (hg : sourceValid g) {q : Split} (hq : q ∈ rules g) :
    Disjoint q.1 q.2 := by
  rw [(source_rules hg hq).2.1]
  exact Finset.disjoint_sdiff

private theorem source_scope {x : Side} {gs : List Source} (hv : validInput x gs) {g : Source}
    (hg : g ∈ gs) : g.taxa ⊆ x := by
  intro t ht
  exact hv.2 ▸ Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg, ht⟩

private theorem pair_in_two_directions {x s : Side} {r : Hierarchy}
    (hp : directionPartition x r) (hx : s ⊆ x) (hn : s.Nonempty)
    (hno : ¬ ∃ d ∈ r, s ⊆ d) :
    ∃ p ⊆ s, p.card = 2 ∧ ¬ ∃ d ∈ r, p ⊆ d := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨d, hd, had⟩ := direction_at hp a (hx ha)
  have hmissing : ∃ b ∈ s, b ∉ d := by
    by_contra hi
    exact hno ⟨d, hd, fun b hb => not_not.mp (fun he => hi ⟨b,hb,he⟩)⟩
  obtain ⟨b, hb, hbd⟩ := hmissing
  have hab : a ≠ b := fun he => hbd (he ▸ had)
  refine ⟨{a,b}, ?_, by simp [hab], ?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ha
    · exact (Finset.mem_singleton.mp ht).symm ▸ hb
  · rintro ⟨e, he, hsub⟩
    have hae : a ∈ e := hsub (Finset.mem_insert_self _ _)
    have hbe : b ∈ e := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    by_cases hdEq : d = e
    · exact hbd (hdEq.symm ▸ hbe)
    · exact Finset.disjoint_left.mp (hp.2.2 d hd e he hdEq) had hae

set_option maxHeartbeats 1200000 in
private theorem soft_compatibility_rows {x : Side} {r : Hierarchy} {g : Source}
    (hg : sourceValid g) (hx : g.taxa ⊆ x) (hp : directionPartition x r) :
    (∀ q ∈ rules g, vertexCompatible r q) ↔
      ∀ q ∈ quartets g, projection r (q.1 ∪ q.2) ∈ quartetRows q.1 q.2 := by
  constructor
  · intro all q hq
    obtain ⟨s, hs, htwo⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp htwo
    obtain ⟨hsub₁, hsize₁⟩ := Finset.mem_powersetCard.mp h₁
    obtain ⟨hsub₂, hsize₂⟩ := Finset.mem_powersetCard.mp h₂
    have hdis := (source_rule_disjoint hg hs).mono hsub₁ hsub₂
    have subx : q.1 ∪ q.2 ⊆ x := by
      apply (Finset.union_subset_union hsub₁ hsub₂).trans
      rw [source_rule_union hg hs]
      exact hx
    have hq₁ : q.1.Nonempty := Finset.card_pos.mp (by omega)
    have hq₂ : q.2.Nonempty := Finset.card_pos.mp (by omega)
    apply quartetRows_complete hsize₁ hsize₂ hdis (restrict_directions hp subx)
    apply (vertexCompatible_projection hq₁ hq₂ subset_rfl).mpr
    rcases all s hs with ⟨d, hd, hh⟩ | ⟨d, hd, hh⟩
    · exact Or.inl ⟨d,hd,hsub₁.trans hh⟩
    · exact Or.inr ⟨d,hd,hsub₂.trans hh⟩
  · intro all q hq
    have hsource := source_rules hg hq
    have h₁ := hsource.2.2.1
    have h₂ := hsource.2.2.2
    have hq₁ : q.1.Nonempty := Finset.card_pos.mp (by omega)
    have hq₂ : q.2.Nonempty := Finset.card_pos.mp (by omega)
    have union : q.1 ∪ q.2 ⊆ x := by rw [source_rule_union hg hq]; exact hx
    by_contra hn
    have hn₁ : ¬ ∃ d ∈ r, q.1 ⊆ d := fun he => hn (Or.inl he)
    have hn₂ : ¬ ∃ d ∈ r, q.2 ⊆ d := fun he => hn (Or.inr he)
    obtain ⟨a, ha, hca, hnA⟩ := pair_in_two_directions hp (Finset.subset_union_left.trans union) hq₁ hn₁
    obtain ⟨b, hb, hcb, hnB⟩ := pair_in_two_directions hp (Finset.subset_union_right.trans union) hq₂ hn₂
    have hr : (a,b) ∈ quartets g := Finset.mem_biUnion.mpr
      ⟨q,hq, Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨ha,hca⟩,
        Finset.mem_powersetCard.mpr ⟨hb,hcb⟩⟩⟩
    have hA : a.Nonempty := Finset.card_pos.mp (by omega)
    have hB : b.Nonempty := Finset.card_pos.mp (by omega)
    have hrows : projection r (a ∪ b) ∈ quartetRows a b := all (a,b) hr
    have hdis : Disjoint a b := (source_rule_disjoint hg hq).mono ha hb
    have localGood : vertexCompatible (projection r (a ∪ b)) (a,b) := quartetRows_sound hdis hrows
    have ok := (vertexCompatible_projection hA hB subset_rfl).mp localGood
    exact ok.elim hnA hnB

theorem direction_at_unique {x p q : Side} {r : Hierarchy} (hp : directionPartition x r)
    (hpr : p ∈ r) (hqr : q ∈ r) {t : ℕ} (htp : t ∈ p) (htq : t ∈ q) : p = q := by
  by_contra hn
  exact Finset.disjoint_left.mp (hp.2.2 p hpr q hqr hn) htp htq

private theorem partition_has_full {x : Side} {r : Hierarchy} (hp : directionPartition x r)
    (hr : x ∈ r) : r = {x} := by
  ext t
  constructor
  · intro ht
    obtain ⟨z, hz⟩ := hp.1 t ht
    exact Finset.mem_singleton.mpr (direction_at_unique hp ht hr hz (direction_subset hp ht hz))
  · intro ht
    exact (Finset.mem_singleton.mp ht).symm ▸ hr

private theorem clade_rule {g : Source} {c : Side} (hc : c ∈ g.tree)
    (hsize : 1 < c.card) (hcompl : 1 < (g.taxa \ c).card) :
    (c, g.taxa \ c) ∈ rules g :=
  Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc,hsize,hcompl⟩, rfl⟩

private theorem binaryRows_sound {g : Source} {r : Hierarchy} (hg : sourceValid g)
    (hr : r ∈ binaryRows g) : ∀ q ∈ rules g, vertexCompatible r q := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hcT, hcCard, hcComp⟩ := Finset.mem_filter.mp hc
  have htop : topology g.taxa g.anchor g.tree := by
    unfold sourceValid at hg
    split at hg
    · rw [hg.2] at hcT
      simp at hcT
    · exact hg
  simp only [binaryRows, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hr
  rcases hr with rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact Or.inl ⟨g.taxa, Finset.mem_singleton_self _,
      (htop.2.2.1 c hcT).2.trans (Finset.erase_subset _ _)⟩
  · rcases htop.2.2.2.2.1 c hcT s hs with hd | hi | hi
    · exact Or.inl ⟨g.taxa \ s, by simp, fun t ht => Finset.mem_sdiff.mpr
        ⟨(htop.2.2.1 c hcT).2.trans (Finset.erase_subset _ _) ht,
          fun hm => Finset.disjoint_left.mp hd ht hm⟩⟩
    · exact Or.inl ⟨s, by simp, hi⟩
    · exact Or.inr ⟨g.taxa \ s, by simp,
        fun t ht => Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp ht).1, fun hm => (Finset.mem_sdiff.mp ht).2 (hi hm)⟩⟩
  · obtain ⟨hsT, hsCard⟩ := Finset.mem_filter.mp hs
    have hreal : realizes g.tree (c, g.taxa \ c) :=
      realized_from_side hcT subset_rfl Finset.disjoint_sdiff
    exact local_compat_of_realized htop Finset.disjoint_sdiff
      (Finset.union_subset ((htop.2.2.1 c hcT).2.trans (Finset.erase_subset _ _)) Finset.sdiff_subset)
      hreal s hsT

private theorem source_binary_boundary {g : Source}
    (ht : topology g.taxa g.anchor g.tree) (hb : binary g.tree) {u : Side}
    (hu : u.Nonempty) (hsub : u ⊆ g.taxa.erase g.anchor)
    (tested : ∀ c ∈ g.tree, 1 < c.card → 1 < (g.taxa \ c).card →
      Disjoint u c ∨ u ⊆ c ∨ c ⊆ u) : u ∈ g.tree := by
  apply binary_compatible ht hb hu hsub
  intro c hc
  have hcpos := (ht.2.2.1 c hc).1.card_pos
  by_cases hcs : 1 < c.card
  · by_cases hcc : 1 < (g.taxa \ c).card
    · exact tested c hc hcs hcc
    · have hz : g.anchor ∈ g.taxa \ c := Finset.mem_sdiff.mpr
        ⟨ht.1, fun hm => Finset.notMem_erase _ _ ((ht.2.2.1 c hc).2 hm)⟩
      have hpos : 0 < (g.taxa \ c).card := Finset.card_pos.mpr ⟨g.anchor,hz⟩
      have hcomp : g.taxa \ c = {g.anchor} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hz)
        simp only [Finset.card_singleton]
        omega
      exact Or.inr (Or.inl (fun t ht' => by
        have hm := Finset.mem_erase.mp (hsub ht')
        by_contra hmiss
        have hmem : t ∈ g.taxa \ c := Finset.mem_sdiff.mpr ⟨hm.2, hmiss⟩
        rw [hcomp] at hmem
        exact hm.1 (Finset.mem_singleton.mp hmem)))
  · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp (by omega : c.card = 1)
    by_cases hm : t ∈ u
    · exact Or.inr (Or.inr (Finset.singleton_subset_iff.mpr hm))
    · exact Or.inl (Finset.disjoint_left.mpr (fun _ hx hy =>
        hm ((Finset.mem_singleton.mp hy) ▸ hx)))

set_option maxHeartbeats 1400000 in
private theorem binaryRows_complete {g : Source} {r : Hierarchy}
    (hg : sourceValid g) (hb : binary g.tree) (hp : directionPartition g.taxa r)
    (hcompat : ∀ q ∈ rules g, vertexCompatible r q) : r ∈ binaryRows g := by
  unfold sourceValid at hg
  split at hg
  · rename_i hone
    obtain ⟨p, hpr, _⟩ := direction_at hp g.anchor hg.1
    have he : p = g.taxa := Finset.eq_of_subset_of_card_le (direction_subset hp hpr) (by
      have hpos := (hp.1 p hpr).card_pos
      omega)
    rw [partition_has_full hp (he ▸ hpr)]
    exact Finset.mem_insert_self _ _
  · have ht : topology g.taxa g.anchor g.tree := hg
    obtain ⟨p, hpr, hap⟩ := direction_at hp g.anchor ht.1
    by_cases hfull : p = g.taxa
    · rw [partition_has_full hp (hfull ▸ hpr)]
      exact Finset.mem_insert_self _ _
    let u := g.taxa \ p
    have hsubp := direction_subset hp hpr
    have hu : u.Nonempty := by
      by_contra hn
      apply hfull
      apply Finset.Subset.antisymm hsubp
      intro t ht'
      by_contra hmiss
      exact hn ⟨t, Finset.mem_sdiff.mpr ⟨ht',hmiss⟩⟩
    have hroot : u ⊆ g.taxa.erase g.anchor := by
      intro t ht'
      obtain ⟨htx, htp⟩ := Finset.mem_sdiff.mp ht'
      exact Finset.mem_erase.mpr ⟨fun he => htp (he.symm ▸ hap), htx⟩
    have negp : Disjoint u p := Finset.disjoint_sdiff.symm
    have complement_u : g.taxa \ u = p := by
      ext t
      simp only [u, Finset.mem_sdiff]
      constructor
      · rintro ⟨ht', hn⟩
        exact not_not.mp (fun hmiss => hn ⟨ht',hmiss⟩)
      · exact fun ht' => ⟨hsubp ht', fun h => h.2 ht'⟩
    have original_anchor (c : Side) (hc : c ∈ g.tree) : g.anchor ∈ g.taxa \ c :=
      Finset.mem_sdiff.mpr ⟨ht.1, fun hm => Finset.notMem_erase _ _ ((ht.2.2.1 c hc).2 hm)⟩
    have uclade : u ∈ g.tree := by
      apply source_binary_boundary ht hb hu hroot
      intro c hc hcSize hcComp
      rcases hcompat (c, g.taxa \ c) (clade_rule hc hcSize hcComp) with ⟨d, hd, h⟩ | ⟨d, hd, h⟩
      · by_cases he : d = p
        · exact Or.inl (negp.mono_right (he ▸ h))
        · exact Or.inr (Or.inr (h.trans (other_direction_subset hp hpr hd he)))
      · have he := direction_at_unique hp hd hpr (h (original_anchor c hc)) hap
        have hinc : g.taxa \ c ⊆ p := he ▸ h
        refine Or.inr (Or.inl (fun t ht' => ?_))
        obtain ⟨htx, htp⟩ := Finset.mem_sdiff.mp ht'
        by_contra hmiss
        exact htp (hinc (Finset.mem_sdiff.mpr ⟨htx,hmiss⟩))
    have away (d : Side) (hd : d ∈ r) (hdp : d ≠ p) : d ∈ g.tree := by
      have hdu := other_direction_subset hp hpr hd hdp
      apply source_binary_boundary ht hb (hp.1 d hd) (hdu.trans hroot)
      intro c hc hcSize hcComp
      rcases hcompat (c, g.taxa \ c) (clade_rule hc hcSize hcComp) with ⟨e, he, h⟩ | ⟨e, he, h⟩
      · by_cases hed : e = d
        · exact Or.inr (Or.inr (hed ▸ h))
        · exact Or.inl ((hp.2.2 d hd e he (fun heq => hed heq.symm)).mono_right h)
      · have hep : e = p := direction_at_unique hp he hpr (h (original_anchor c hc)) hap
        have hinc : g.taxa \ c ⊆ p := hep ▸ h
        refine Or.inr (Or.inl (fun t ht' => ?_))
        obtain ⟨htx, htp⟩ := Finset.mem_sdiff.mp (hdu ht')
        by_contra hmiss
        exact htp (hinc (Finset.mem_sdiff.mpr ⟨htx,hmiss⟩))
    by_cases hur : u ∈ r
    · have hrow : r = {u, p} := by
        ext d
        constructor
        · intro hd
          by_cases he : d = p
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr he)
          · obtain ⟨t, ht'⟩ := hp.1 d hd
            have htu : t ∈ u := other_direction_subset hp hpr hd he ht'
            exact Finset.mem_insert.mpr (Or.inl (direction_at_unique hp hd hur ht' htu))
        · intro hd
          rcases Finset.mem_insert.mp hd with rfl | hd
          · exact hur
          · exact (Finset.mem_singleton.mp hd).symm ▸ hpr
      have sourceEdge : ({u, g.taxa \ u} : Hierarchy) ∈ g.tree.image (fun a => ({a, g.taxa \ a} : Hierarchy)) :=
        Finset.mem_image.mpr ⟨u,uclade,rfl⟩
      rw [complement_u] at sourceEdge
      rw [hrow]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ sourceEdge)
    · have usz : 1 < u.card := by
        by_contra hn
        obtain ⟨t, ht'⟩ := hu
        obtain ⟨d, hd, htd⟩ := direction_at hp t (Finset.mem_sdiff.mp ht').1
        have hdp : d ≠ p := fun he => (Finset.mem_sdiff.mp ht').2 (he ▸ htd)
        have hdu : d ⊆ u := other_direction_subset hp hpr hd hdp
        have ne := (hp.1 d hd).card_pos
        have he : d = u := Finset.eq_of_subset_of_card_le hdu (by omega)
        exact hur (he ▸ hd)
      have hparts := ht.2.2.2.2.2 u uclade usz
      have contained (d : Side) (hd : d ∈ r) (hdp : d ≠ p) :
          ∃ c ∈ parts u g.tree, d ⊆ c :=
        part_covering (away d hd hdp) (Finset.ssubset_iff_subset_ne.mpr
          ⟨other_direction_subset hp hpr hd hdp, fun he => hur (he ▸ hd)⟩)
      have clade_part (c : Side) (hc : c ∈ parts u g.tree) : c ∈ r := by
        have hcT := (Finset.mem_filter.mp hc).1
        have hcU := (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp hc).2.1).1
        obtain ⟨t, htC⟩ := (ht.2.2.1 c hcT).1
        have correspond (d : Side) (hd : d ∈ r) (htD : t ∈ d) : d ⊆ c := by
          have hdp : d ≠ p := fun he => (Finset.mem_sdiff.mp (hcU htC)).2 (he ▸ htD)
          obtain ⟨e, he, hde⟩ := contained d hd hdp
          by_cases heq : e = c
          · exact heq ▸ hde
          · exact False.elim (Finset.disjoint_left.mp (hparts.2.2.2 e he c hc heq) (hde htD) htC)
        by_cases hcSize : 1 < c.card
        · have hz := original_anchor c hcT
          obtain ⟨q, hqu, hqc⟩ := Finset.exists_of_ssubset (Finset.mem_filter.mp hc).2.1
          have hqout : q ∈ g.taxa \ c := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hqu).1, hqc⟩
          have hqn : q ≠ g.anchor := fun he => (Finset.mem_sdiff.mp hqu).2 (he ▸ hap)
          have hpos : 1 < (g.taxa \ c).card := Finset.one_lt_card.mpr ⟨q,hqout,g.anchor,hz,hqn⟩
          have hn : ¬ ∃ d ∈ r, g.taxa \ c ⊆ d := by
            rintro ⟨d,hd,h⟩
            have he := direction_at_unique hp hd hpr (h hz) hap
            exact (Finset.mem_sdiff.mp hqu).2 (he ▸ h hqout)
          obtain ⟨d, hd, hcd⟩ := (hcompat (c,g.taxa \ c) (clade_rule hcT hcSize hpos)).resolve_right hn
          have he := Finset.Subset.antisymm (correspond d hd (hcd htC)) hcd
          exact he ▸ hd
        · obtain ⟨d, hd, htd⟩ := direction_at hp t ((Finset.mem_sdiff.mp (hcU htC)).1)
          have hpos := (ht.2.2.1 c hcT).1.card_pos
          have he := Finset.eq_of_subset_of_card_le (correspond d hd htd) (by
            have hne := (hp.1 d hd).card_pos
            omega)
          exact he ▸ hd
      have hrow : r = atVertex g.taxa u g.tree := by
        unfold atVertex
        rw [complement_u]
        ext d
        constructor
        · intro hd
          by_cases he : d = p
          · exact Finset.mem_insert.mpr (Or.inl he)
          · obtain ⟨c, hc, hdc⟩ := contained d hd he
            obtain ⟨t, ht'⟩ := hp.1 d hd
            have heq := direction_at_unique hp hd (clade_part c hc) ht' (hdc ht')
            exact Finset.mem_insert_of_mem (heq.symm ▸ hc)
        · intro hd
          rcases Finset.mem_insert.mp hd with rfl | hd
          · exact hpr
          · exact clade_part d hd
      have srcVertex :
          atVertex g.taxa u g.tree ∈
            (g.tree.filter (fun a => 1 < a.card)).image (fun a => atVertex g.taxa a g.tree) :=
        Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨uclade,usz⟩,rfl⟩
      rw [hrow]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ srcVertex)

private theorem source_compat_projection {g : Source} {r : Hierarchy}
    (hg : sourceValid g) (q : Split) (hq : q ∈ rules g) :
    vertexCompatible (projection r g.taxa) q ↔ vertexCompatible r q := by
  rcases q with ⟨a,b⟩
  have hs := source_rules hg hq
  have h₁ : 1 < a.card := hs.2.2.1
  have h₂ : 1 < b.card := hs.2.2.2
  have hunion : a ∪ b = g.taxa := source_rule_union hg hq
  exact vertexCompatible_projection (Finset.card_pos.mp (by omega))
    (Finset.card_pos.mp (by omega)) (le_of_eq hunion)

set_option maxHeartbeats 1400000 in
/-- Source restrictions in the hierarchy model. The outside direction always contains o. -/
theorem local_test (x : Side) (o : ℕ) (gs : List Source) (h : Hierarchy)
    (_hx : 3 ≤ x.card) (ht : topology x o h) (hv : validInput x gs) :
    (∀ g ∈ gs, displays h g) ↔
      ∀ s ∈ h, 1 < s.card → allowed gs (atVertex x s h) := by
  constructor
  · intro displays_all s hs hsize g hg
    have hg' : sourceValid g := hv.1 g hg
    have hy := source_scope hv hg
    have hp := atVertex_partition ht hs hsize
    have compat (q : Split) (hq : q ∈ rules g) : vertexCompatible (atVertex x s h) q := by
      cases q with
      | mk a b =>
        have sub : a ∪ b ⊆ x := by
          have he : a ∪ b = g.taxa := source_rule_union hg' hq
          rw [he]
          exact hy
        exact local_compat_of_realized ht (source_rule_disjoint hg' hq) sub (displays_all g hg _ hq) s hs
    by_cases hb : binary g.tree
    · rw [ite_eq_left hb]
      exact binaryRows_complete hg' hb (restrict_directions hp hy)
        (fun q hq => (source_compat_projection hg' q hq).mpr (compat q hq))
    · rw [ite_eq_right hb]
      exact (soft_compatibility_rows hg' hy hp).mp compat
  · intro locals g hg r hr
    have hg' : sourceValid g := hv.1 g hg
    have hy := source_scope hv hg
    cases r with
    | mk a b =>
      have parts : (a,b).1 ⊆ g.taxa ∧ (a,b).2 = g.taxa \ (a,b).1 ∧
          1 < (a,b).1.card ∧ 1 < (a,b).2.card := source_rules hg' hr
      have sub : a ∪ b ⊆ x := by
        have he : a ∪ b = g.taxa := source_rule_union hg' hr
        rw [he]
        exact hy
      apply realizes_of_local_compat ht parts.2.2.1 parts.2.2.2 (source_rule_disjoint hg' hr) sub
      intro s hs hsize
      have hrow := locals s hs hsize g hg
      by_cases hb : binary g.tree
      · rw [ite_eq_left hb] at hrow
        exact (source_compat_projection hg' (a,b) hr).mp (binaryRows_sound hg' hrow (a,b) hr)
      · rw [ite_eq_right hb] at hrow
        exact (soft_compatibility_rows hg' hy (atVertex_partition ht hs hsize)).mpr hrow (a,b) hr

theorem local_glue_root {s : Side} {o : ℕ} {h : Hierarchy}
    (ho : o ∉ s) (ht : topology (insert o s) o h) :
    glue s (parts s h) (fun a => atClade h a.val) = h := by
  have hdecomp := root_decomposition ht
  rw [erase_fresh_insert ho] at hdecomp
  have he : glue s (parts s h) (fun a => atClade h a.val) =
      insert s ((parts s h).biUnion (atClade h)) := by
    ext t
    rw [mem_glue, Finset.mem_insert, Finset.mem_biUnion]
    exact or_congr_right ⟨fun ⟨a,ha⟩ => ⟨a.val,a.property,ha⟩,
      fun ⟨a,ha,htar⟩ => ⟨⟨a,ha⟩,htar⟩⟩
  exact he.trans hdecomp.symm

end ParentCounts
