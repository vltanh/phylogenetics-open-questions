module

public import FixingExtremum.Base

@[expose] public section

namespace FixingExtremum

variable {α : Type*} [DecidableEq α]

theorem mem_profile_iff {U A : Finset α} {D : Finset (Finset α)} {x : α} {t : Finset α} :
    t ∈ profile U A D x ↔ t ⊆ U \ A ∧ insert x t ∈ D := by
  simp [profile]

private theorem outside_not_mem {U A t : Finset α} (outside : t ⊆ U \ A) {x} (hx : x ∈ A) :
    x ∉ t := fun h => (Finset.mem_sdiff.mp (outside h)).2 hx

private theorem single_intersection {U A t : Finset α} {x : α} (hx : x ∈ A) (outside : t ⊆ U \ A) :
    insert x t ∩ A = {x} := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hz, za⟩ => hz.resolve_right (outside_not_mem outside za),
    fun eq => ⟨Or.inl eq, eq ▸ hx⟩⟩

private theorem one_sided_profile_witness {U A : Finset α} {D : Finset (Finset α)}
    (st : Stable U D) (sub : A ⊆ U) {x y : α} (hx : x ∈ A) (hy : y ∈ A)
    (diff : ¬profile U A D x ⊆ profile U A D y) :
    ∃ F ∈ D, F ∩ A = {x,y} := by
  obtain ⟨t, ht, no⟩ := Finset.not_subset.mp diff
  obtain ⟨out, hit⟩ := mem_profile_iff.mp ht
  have ne : x ≠ y := fun h => no (h ▸ ht)
  have yn : y ∉ insert x t :=
    fun h => (Finset.mem_insert.mp h).elim (fun e => ne e.symm) (outside_not_mem out hy)
  obtain ⟨z, hz, hzD⟩ := st _ hit y (sub hy) yn
  have zx : z ≠ x := by
    rintro rfl
    rw [Finset.erase_insert (outside_not_mem out hx)] at hzD
    exact no (mem_profile_iff.mpr ⟨out, hzD⟩)
  refine ⟨_, hzD, ?_⟩
  ext w
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨h, ha⟩
    exact h.elim Or.inr (fun ⟨_, h'⟩ => Or.inl (h'.resolve_right (outside_not_mem out ha)))
  · rintro (rfl | rfl)
    · exact ⟨Or.inr ⟨Ne.symm zx, Or.inl rfl⟩, hx⟩
    · exact ⟨Or.inl rfl, hy⟩

/-- Different profiles force a member with precisely this pair in A. -/
theorem differing_profiles_witness {U A : Finset α} {D : Finset (Finset α)}
    (st : Stable U D) (sub : A ⊆ U) {x y : α} (hx : x ∈ A) (hy : y ∈ A)
    (diff : profile U A D x ≠ profile U A D y) :
    ∃ F ∈ D, F ∩ A = {x,y} := by
  by_cases le : profile U A D x ⊆ profile U A D y
  · have rev : ¬profile U A D y ⊆ profile U A D x := fun h => diff (le_antisymm le h)
    simpa only [Finset.pair_comm y x] using one_sided_profile_witness st sub hy hx rev
  · exact one_sided_profile_witness st sub hx hy le

/-- Each entry of each profile gives a distinct member with singleton A-intersection. -/
theorem profile_sum_le_singletons (U A : Finset α) (D : Finset (Finset α)) :
    ∑ x ∈ A, (profile U A D x).card ≤ (D.filter (fun F => (F ∩ A).card = 1)).card := by
  classical
  rw [← Finset.card_sigma]
  let encode := fun z : Sigma (fun _ : α => Finset α) => insert z.1 z.2
  apply Finset.card_le_card_of_injOn encode
  · intro z hz
    obtain ⟨hx,ht⟩ := Finset.mem_sigma.mp hz
    obtain ⟨out,hit⟩ := mem_profile_iff.mp ht
    exact Finset.mem_filter.mpr ⟨hit, by simp [encode, single_intersection hx out]⟩
  · rintro ⟨x,t⟩ hz ⟨y,s⟩ hw eq
    obtain ⟨hx, ht⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hy, hs⟩ := Finset.mem_sigma.mp hw
    have out := (mem_profile_iff.mp ht).1
    have out' := (mem_profile_iff.mp hs).1
    change insert x t = insert y s at eq
    have same := congrArg (fun f : Finset α => f ∩ A) eq
    change insert x t ∩ A = insert y s ∩ A at same
    rw [single_intersection hx out, single_intersection hy out', Finset.singleton_inj] at same
    change x = y at same
    subst y
    have z := congrArg (fun f : Finset α => f.erase x) eq
    simpa only [Finset.erase_insert (outside_not_mem out hx),
      Finset.erase_insert (outside_not_mem out' hy), Sigma.mk.injEq, heq_eq_eq, true_and] using z

/-- Every pair from the two sides produces a distinct nonsingleton member. -/
theorem split_pairs_le_nonsingletons {U A : Finset α} {D : Finset (Finset α)} {H : Finset α}
    (st : Stable U D) (sub : A ⊆ U) (inside : H ⊆ A)
    (diff : ∀ x ∈ H, ∀ y ∈ A \ H, profile U A D x ≠ profile U A D y) :
    H.card * (A \ H).card ≤ (D.filter (fun F => ¬(F ∩ A).card = 1)).card := by
  classical
  let pairs := H ×ˢ (A \ H)
  have witness (p : ↥pairs) : ∃ F ∈ D, F ∩ A = {p.1.1,p.1.2} := by
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp p.property
    exact differing_profiles_witness st sub (inside hx) (Finset.mem_sdiff.mp hy).1
      (diff _ hx _ hy)
  let chooseF := fun p : ↥pairs => Classical.choose (witness p)
  have spec (p : ↥pairs) : chooseF p ∈ D ∧ chooseF p ∩ A = {p.1.1,p.1.2} :=
    Classical.choose_spec (witness p)
  let encode (p : ↥pairs) : ↥(D.filter (fun F => ¬(F ∩ A).card = 1)) :=
    ⟨chooseF p, by
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp p.property
      have ne : p.1.1 ≠ p.1.2 := fun e => (Finset.mem_sdiff.mp hy).2 (e ▸ hx)
      exact Finset.mem_filter.mpr ⟨(spec p).1, by simp [(spec p).2, Finset.card_pair ne]⟩⟩
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injective (f := encode)
  intro p q eq
  have same : {p.1.1, p.1.2} = ({q.1.1, q.1.2} : Finset α) := by
    rw [← (spec p).2, ← (spec q).2]
    exact congrArg (fun z => z.val ∩ A) eq
  obtain ⟨px,py⟩ := Finset.mem_product.mp p.property
  obtain ⟨qx,qy⟩ := Finset.mem_product.mp q.property
  have check {x} (h : x ∈ ({p.1.1, p.1.2} : Finset α)) : x = q.1.1 ∨ x = q.1.2 := by
    rw [same] at h
    simpa using h
  apply Subtype.ext
  apply Prod.ext
  · exact (check (x := p.1.1) (by simp)).resolve_right
      (fun e => (Finset.mem_sdiff.mp qy).2 (e ▸ px))
  · exact (check (x := p.1.2) (by simp)).resolve_left
      (fun e => (Finset.mem_sdiff.mp py).2 (e.symm ▸ qx))

/-- Elements in one profile class can be paired with every element outside
that class, in addition to the entire singleton-profile contribution. -/
theorem profile_class_bound {U A H : Finset α} {D : Finset (Finset α)}
    (st : Stable U D) (sub : A ⊆ U) (inside : H ⊆ A)
    (diff : ∀ x ∈ H, ∀ y ∈ A \ H, profile U A D x ≠ profile U A D y) :
    (∑ x ∈ A, (profile U A D x).card) + H.card * (A \ H).card ≤ D.card := by
  have h := Nat.add_le_add (profile_sum_le_singletons U A D)
    (split_pairs_le_nonsingletons st sub inside diff)
  rwa [Finset.card_filter_add_card_filter_not] at h

/-- If every profile has at least r entries and they are not all equal,
the total has a further contribution of at least |A|-1 distinct members. -/
theorem mixed_profiles_bound {U A : Finset α} {D : Finset (Finset α)} {r : ℕ}
    (st : Stable U D) (sub : A ⊆ U)
    (lower : ∀ x ∈ A, r ≤ (profile U A D x).card)
    (mixed : ∃ x ∈ A, ∃ y ∈ A, profile U A D x ≠ profile U A D y) :
    A.card * r + (A.card - 1) ≤ D.card := by
  classical
  obtain ⟨x,hx,y,hy,diff⟩ := mixed
  let H := A.filter (fun z => profile U A D z = profile U A D x)
  have inside : H ⊆ A := Finset.filter_subset _ _
  have pos : 0 < H.card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  have outside : y ∈ A \ H := Finset.mem_sdiff.mpr ⟨hy, fun h => diff (Finset.mem_filter.mp h).2.symm⟩
  have pos' : 0 < (A \ H).card := Finset.card_pos.mpr ⟨_,outside⟩
  have total := profile_class_bound st sub inside (fun z hz w hw eq =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1,
      eq.symm.trans (Finset.mem_filter.mp hz).2⟩))
  have first : A.card * r ≤ ∑ z ∈ A, (profile U A D z).card := by
    simpa using Finset.sum_le_sum lower
  have size := Finset.card_sdiff_add_card_eq_card inside
  have prod : A.card - 1 ≤ H.card * (A \ H).card := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos')
    rw [hi, hj] at size ⊢
    simp only [Nat.succ_mul, Nat.mul_succ]
    omega
  omega

end FixingExtremum
