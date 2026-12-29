module

public import HaplotypeCuts.SolveDefs
public import HaplotypeCuts.Haplotypes

@[expose] public section

namespace HaplotypeCuts

open Finset Function

variable {J : Type*} {g f : Genotype J} {S : Finset (Genotype J)}
  {u v : Haplotype J} {P H : Finset (Haplotype J)} {i j : J} {c : Bool}
  {d : Genotype J → Bool}

theorem fixed_ne_two (b : Bool) : fixed b ≠ 2 := by cases b <;> decide

theorem fixed_iff : blend u v i = fixed c ↔ u i = c ∧ v i = c := by
  cases hu : u i <;> cases hv : v i <;> cases c <;> simp [blend, fixed, hu, hv]

theorem Missing.symm (h : Missing P i j) : Missing P j i := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨b, a, fun x hx hv hu => h x hx hu hv⟩

theorem Perfect.subset (h : Perfect P) (sub : H ⊆ P) : Perfect H := by
  intro a b
  obtain ⟨x, y, hx⟩ := h a b
  exact ⟨x, y, fun h hh => hx h (sub hh)⟩

/-- `lem:demand` Full demands are equivalent to the perfect phylogeny budget. -/
theorem mpph_iff (S : Finset (Genotype J)) (p : ℕ) :
    MPPH S p ↔ Affordable S (fun _ => true) p := by
  classical
  constructor
  · rintro ⟨P, hP, h, hsize⟩
    refine ⟨P, ⟨P, hP, ?_⟩, hsize⟩
    intro g hg
    obtain ⟨u, hu, v, hv, huv⟩ := h g hg
    exact ⟨u, hu, v, hv, huv, hu, fun _ => hv⟩
  · rintro ⟨H, ⟨P, hP, h⟩, hsize⟩
    refine ⟨P ∩ H, hP.subset inter_subset_left, ?_, (card_le_card inter_subset_right).trans hsize⟩
    intro g hg
    obtain ⟨u, hu, v, hv, huv, hm, hn⟩ := h g hg
    exact ⟨u, mem_inter.mpr ⟨hu, hm⟩, v, mem_inter.mpr ⟨hv, hn rfl⟩, huv⟩

variable [Fintype J] [DecidableEq J]

theorem Perfect.project (hP : Perfect P) (i : J) (c : Bool) :
    Perfect (P.image fun h => update h i c) := by
  intro a b
  by_cases ha : a = i
  · refine ⟨!c, false, ?_⟩
    intro u hu
    obtain ⟨v, _, rfl⟩ := mem_image.mp hu
    simp [ha]
  by_cases hb : b = i
  · refine ⟨false, !c, ?_⟩
    intro u hu
    obtain ⟨v, _, rfl⟩ := mem_image.mp hu
    simp [hb]
  obtain ⟨x, y, h⟩ := hP a b
  refine ⟨x, y, ?_⟩
  intro u hu
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
  simpa only [update_of_ne ha, update_of_ne hb] using h v hv

theorem Perfect.outlier (hP : Perfect P) (same : ∀ x ∈ P, x i = c)
    (u : Haplotype J) (hu : u ∈ P) :
    Perfect (insert (update u i (!c)) P) := by
  let w := update u i (!c)
  have first (a : J) : Missing (insert w P) i a := by
    refine ⟨!c, !(w a), ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · simp [same x hx]
  intro a b
  by_cases ha : a = i
  · rw [ha]
    exact first b
  by_cases hb : b = i
  · rw [hb]
    exact (first a).symm
  obtain ⟨x, y, h⟩ := hP a b
  refine ⟨x, y, ?_⟩
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · simpa only [update_of_ne ha, update_of_ne hb] using h u hu
  exact h v hv

omit [Fintype J] in
theorem update_blend (u v : Haplotype J) (i : J) (c : Bool) :
    blend (update u i c) (update v i c) = update (blend u v) i (fixed c) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [update_self, fixed_iff]
    simp
  simp [blend, hj]

omit [Fintype J] in
theorem restore_blend (hg : g i = 2) (huv : blend u v = update g i (fixed c)) :
    blend u (update v i (!c)) = g := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [hg, blend_two_iff, update_self]
    have hu := (fixed_iff.mp ((congrFun huv i).trans (update_self ..))).1
    simp [hu]
  simpa [blend, hj] using congrFun huv j

theorem Pendant.project (pend : Pendant S g i c) (pay : Pays S d H) :
    ∃ K, Pays (strip S g i c) (relax S d g) K ∧
      K.card + (d g).toNat ≤ H.card := by
  obtain ⟨P, hp, pay⟩ := pay
  let w := fun x : Haplotype J => update x i c
  let T := H.filter fun x => d g → x i = c
  have inside (x : Haplotype J) (hx : x ∈ H) (hx' : d g → x i = c) :
      w x ∈ T.image w := mem_image_of_mem w (mem_filter.mpr ⟨hx, hx'⟩)
  obtain ⟨u, hu, v, hv, huv, hm, hn⟩ := pay g pend.1
  have hne := (blend_two_iff u v i).mp (huv ▸ pend.2.1)
  refine ⟨T.image w, ⟨P.image w, hp.project i c, ?_⟩, ?_⟩
  · intro f hf
    by_cases ht : f ∈ S.erase g
    · have ⟨hfg, hfs⟩ := mem_erase.mp ht
      obtain ⟨a, ha, b, hb, hab, am, bn⟩ := pay f hfs
      have ab := fixed_iff.mp ((congrFun hab i).trans (pend.2.2 f hfs hfg))
      refine ⟨w a, mem_image_of_mem w ha, w b, mem_image_of_mem w hb, ?_,
        inside a am (fun _ => ab.1), fun hd => inside b (bn ?_) (fun _ => ab.2)⟩
      · rw [show blend (w a) (w b) = _ from update_blend a b i c, hab, ← pend.2.2 f hfs hfg]
        exact update_eq_self ..
      simpa [relax, ht] using hd
    have he := (mem_insert.mp hf).resolve_right ht
    have hres : blend (w u) (w v) = f := by rw [he, ← huv]; exact update_blend u v i c
    have free : ∀ x, relax S d g f → x ∈ T.image w := by simp [relax, ht]
    by_cases first : d g → u i = c
    · exact ⟨w u, mem_image_of_mem w hu, w v, mem_image_of_mem w hv, hres, inside u hm first,
        free _⟩
    push Not at first
    have second : v i = c := by
      have z := first.2
      cases hx : u i <;> cases hy : v i <;> cases c <;> simp_all
    exact ⟨w v, mem_image_of_mem w hv, w u, mem_image_of_mem w hu,
      (blend_symm _ _).trans hres, inside v (hn first.1) (fun _ => second), free _⟩
  · apply (Nat.add_le_add_right card_image_le _).trans
    cases hd : d g with
    | false => exact (card_filter_le ..)
    | true =>
      obtain ⟨x, hx, hx'⟩ : ∃ x ∈ H, x i ≠ c := by
        by_cases h : u i = c
        · exact ⟨v, hn hd, fun hv' => hne (h.trans hv'.symm)⟩
        exact ⟨u, hm, h⟩
      have sub : T ⊆ H.erase x := by
        intro y hy
        obtain ⟨hy, hy'⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨fun he => hx' (he ▸ hy' hd), hy⟩
      exact (Nat.add_le_add_right (card_le_card sub) 1).trans (card_erase_add_one hx).le

theorem lift_from (pend : Pendant S g i c)
    (ok : Valid (strip S g i c) (relax S d g) ⟨P, H⟩)
    {a b : Haplotype J} (ha : a ∈ P) (am : a ∈ H) (hb : b ∈ P)
    (hab : blend a b = update g i (fixed c)) :
    let w := update b i (!c)
    let K := if d g then insert w H else H
    Valid S d ⟨insert w (P.filter fun x => x i = c), K⟩ ∧
      K.card ≤ H.card + (d g).toNat := by
  obtain ⟨hp, pay⟩ := ok
  let T := P.filter fun x => x i = c
  have ab := fixed_iff.mp ((congrFun hab i).trans (update_self ..))
  let w := update b i (!c)
  let K := if d g then insert w H else H
  have sub : H ⊆ K := by simp [K]; split <;> simp
  have hbT : b ∈ T := mem_filter.mpr ⟨hb, ab.2⟩
  have perf := (hp.subset (filter_subset _ P)).outlier
    (fun x hx => (mem_filter.mp hx).2) b hbT
  change Valid S d ⟨insert w T, K⟩ ∧ K.card ≤ H.card + (d g).toNat
  refine ⟨⟨perf, ?_⟩, ?_⟩
  · intro y hy
    by_cases h : y = g
    · subst y
      exact ⟨a, mem_insert_of_mem (mem_filter.mpr ⟨ha, ab.1⟩), w, mem_insert_self ..,
        restore_blend pend.2.1 hab, sub am, fun hd => by simp [K, hd]⟩
    have ht := mem_erase.mpr ⟨h, hy⟩
    obtain ⟨u, hu, v, hv, huv, um, vn⟩ := pay y (mem_insert_of_mem ht)
    have uv := fixed_iff.mp ((congrFun huv i).trans (pend.2.2 y hy h))
    exact ⟨u, mem_insert_of_mem (mem_filter.mpr ⟨hu, uv.1⟩), v,
      mem_insert_of_mem (mem_filter.mpr ⟨hv, uv.2⟩), huv, sub um, fun hd =>
      sub (vn (by simp [relax, ht, hd]))⟩
  cases hd : d g <;> simp [K, hd, card_insert_le]

theorem Pendant.lift (pend : Pendant S g i c) (pay : Pays (strip S g i c) (relax S d g) H) :
    ∃ K, Pays S d K ∧ K.card ≤ H.card + (d g).toNat := by
  obtain ⟨P, hp, pay⟩ := pay
  obtain ⟨a, ha, b, hb, hab, am, _⟩ := pay _ (mem_insert_self ..)
  obtain ⟨⟨perf, valid⟩, bound⟩ := lift_from (d := d) pend ⟨hp, pay⟩ ha am hb hab
  exact ⟨_, ⟨_, perf, valid⟩, bound⟩

/-- `lem:strip` Removing a pendant column transfers the exact budget. -/
theorem strip_iff (pend : Pendant S g i c) (d : Genotype J → Bool) (p : ℕ) :
    Affordable S d p ↔ (d g).toNat ≤ p ∧
      Affordable (strip S g i c) (relax S d g) (p - (d g).toNat) := by
  constructor
  · rintro ⟨H, ok, bound⟩
    obtain ⟨K, ok', size⟩ := pend.project ok
    exact ⟨by omega, K, ok', by omega⟩
  · rintro ⟨hp, H, ok, bound⟩
    obtain ⟨K, ok', size⟩ := pend.lift ok
    exact ⟨K, ok', by omega⟩

/-- `lem:strip` Each projection preserves the column bound and removes an active site. -/
theorem strip_progress (pend : Pendant S g i c) {k : ℕ} (sp : Sparse S k) :
    Sparse (strip S g i c) k ∧
      (activeSites (strip S g i c)).card < (activeSites S).card := by
  let t := fun f : Genotype J => update f i (fixed c)
  have eq : strip S g i c = S.image t := by
    ext f
    constructor
    · intro hf
      rcases mem_insert.mp hf with rfl | hf
      · exact mem_image_of_mem t pend.1
      have ⟨h, hf⟩ := mem_erase.mp hf
      exact mem_image.mpr ⟨f, hf, by dsimp [t]; rw [← pend.2.2 f hf h, update_eq_self]⟩
    · intro hf
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
      by_cases h : x = g
      · subst x
        exact mem_insert_self ..
      have he : t x = x := by dsimp [t]; rw [← pend.2.2 x hx h, update_eq_self]
      rw [he]
      exact mem_insert_of_mem (mem_erase.mpr ⟨h, hx⟩)
  have ht (x : Genotype J) (j : J) (h : t x j = 2) : j ≠ i ∧ x j = 2 := by
    by_cases hj : j = i
    · subst j
      exact (fixed_ne_two c (by simpa [t] using h)).elim
    exact ⟨hj, by simpa [t, hj] using h⟩
  rw [eq]
  constructor
  · intro j
    rw [filter_image]
    apply card_image_le.trans
    apply le_trans _ (sp j)
    apply card_le_card
    intro x hx
    obtain ⟨hx, h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, (ht x j h).2⟩
  apply lt_of_le_of_lt _ (card_erase_lt_of_mem (show i ∈ activeSites S from
    mem_filter.mpr ⟨mem_univ i, g, pend.1, pend.2.1⟩))
  apply card_le_card
  intro j hj
  obtain ⟨hj, x, hx, he⟩ := mem_filter.mp hj
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  exact mem_erase.mpr ⟨(ht y j he).1, mem_filter.mpr ⟨hj, y, hy, (ht y j he).2⟩⟩

end HaplotypeCuts
