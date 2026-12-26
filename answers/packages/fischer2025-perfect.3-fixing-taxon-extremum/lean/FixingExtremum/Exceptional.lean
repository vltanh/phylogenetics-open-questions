module

public import FixingExtremum.Profiles

@[expose] public section

namespace FixingExtremum

variable {α : Type*} [DecidableEq α]

/-- In a three-entry profile the two replacements obtained from distinct
    old representatives force the same third entry. -/
private theorem third_entry {γ : Type*} [DecidableEq γ] {P : Finset γ} {x y s t : γ}
    (size : P.card ≤ 3) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y)
    (hs : s ∈ P) (ht : t ∈ P) (hsx : s ≠ x) (hsy : s ≠ y) (htx : t ≠ x) (hty : t ≠ y) :
    s = t := by
  classical
  by_contra h
  have sub : ({x, y, s, t} : Finset γ) ⊆ P := by
    simp [Finset.insert_subset_iff, hx, hy, hs, ht]
  have count := Finset.card_le_card sub
  simp [hxy, hsx.symm, hsy.symm, htx.symm, hty.symm, h] at count
  omega

private theorem replacement {U A R : Finset α} {D : Finset (Finset α)} {z v : α}
    (st : Stable U D) (hz : z ∈ A) (hv : v ∈ U \ A)
    (vn : v ∉ R) (old : R ∈ profile U A D z)
    (allhit : ∀ F ∈ D, ¬Disjoint F A) :
    ∃ t ∈ profile U A D z, v ∈ t ∧ t ⊆ insert v R ∧ t.card = R.card := by
  classical
  obtain ⟨out, member⟩ := mem_profile_iff.mp old
  have vz : v ≠ z := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hz)
  have zn : z ∉ R := fun h => (Finset.mem_sdiff.mp (out h)).2 hz
  have vin : v ∉ insert z R := by simpa using ⟨vz, vn⟩
  obtain ⟨w, hw, new⟩ := st _ member v (Finset.mem_sdiff.mp hv).1 vin
  have wz : w ≠ z := by
    intro eq
    subst w
    rw [Finset.erase_insert zn] at new
    exact allhit _ new (Finset.disjoint_left.mpr (fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (Finset.mem_sdiff.mp hv).2
      · exact (Finset.mem_sdiff.mp (out hx)).2))
  have wr : w ∈ R := (Finset.mem_insert.mp hw).resolve_left wz
  let t := insert v (R.erase w)
  have sub : t ⊆ U \ A := Finset.insert_subset hv ((Finset.erase_subset ..).trans out)
  have comm : insert z t = insert v ((insert z R).erase w) := by
    simp [t, Finset.erase_insert_of_ne (Ne.symm wz), Finset.insert_comm]
  refine ⟨t, mem_profile_iff.mpr ⟨sub, comm ▸ new⟩, Finset.mem_insert_self ..,
    Finset.insert_subset_insert _ (Finset.erase_subset ..), ?_⟩
  have ve : v ∉ R.erase w := fun h => vn (Finset.mem_of_mem_erase h)
  simpa [t, Finset.card_insert_of_notMem ve] using Finset.card_erase_add_one wr

/-- Under equality in the counting bound, the two replacement histories
    force the same profile, even if the two initial entries differ in more
    than one taxon. -/
private theorem exceptional_profile {U A t s : Finset α} {D : Finset (Finset α)} {z v : α}
    (st : Stable U D) (hz : z ∈ A) (hv : v ∈ U \ A)
    (ht : t ∈ profile U A D z) (hs : s ∈ profile U A D z) (hne : t ≠ s)
    (vt : v ∉ t) (vs : v ∉ s) (cards : t.card = s.card)
    (size : (profile U A D z).card ≤ 3) (allhit : ∀ F ∈ D, ¬Disjoint F A) :
    profile U A D z = {t, s, insert v (t ∩ s)} := by
  classical
  obtain ⟨t', ht', v₁, sub₁, c₁⟩ := replacement st hz hv vt ht allhit
  obtain ⟨s', hs', v₂, sub₂, _⟩ := replacement st hz hv vs hs allhit
  have eq := third_entry size ht hs hne ht' hs'
    (fun h => vt (h ▸ v₁)) (fun h => vs (h ▸ v₁))
    (fun h => vt (h ▸ v₂)) (fun h => vs (h ▸ v₂))
  subst s'
  have sub : t' ⊆ insert v (t ∩ s) := by
    intro x hx
    have h₁ := sub₁ hx
    have h₂ := sub₂ hx
    simp only [Finset.mem_insert, Finset.mem_inter] at h₁ h₂ ⊢
    tauto
  have diff : (t ∩ s).card < t.card := by
    by_contra! h
    have eq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : t ∩ s ⊆ t) h
    exact hne (Finset.eq_of_subset_of_card_le (eq ▸ Finset.inter_subset_right : t ⊆ s) cards.ge)
  have card := Finset.card_insert_le v (t ∩ s)
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  subst t'
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, ht, hs, ht']
  · have ne₁ : t ≠ insert v (t ∩ s) := fun h => vt (h.symm ▸ Finset.mem_insert_self ..)
    have ne₂ : s ≠ insert v (t ∩ s) := fun h => vs (h.symm ▸ Finset.mem_insert_self ..)
    simpa [hne, ne₁, ne₂] using size

/-- The exceptional situation of two unequal profiles in a block of size two.
    The numerical assumptions are exactly the two old transversals and the
    additional-entry lower bound already established in the induction. -/
theorem exceptional_mixed_bound {U A t s : Finset α} {D : Finset (Finset α)} {k : ℕ} {v : α}
    (st : Stable U D) (uni : Uniform k U D) (sub : A ⊆ U) (sizeA : A.card = 2)
    (hv : v ∈ U \ A) (vt : v ∉ t) (vs : v ∉ s) (hne : t ≠ s)
    (old : ∀ z ∈ A, t ∈ profile U A D z ∧ s ∈ profile U A D z)
    (lower : ∀ z ∈ A, 3 ≤ (profile U A D z).card)
    (mixed : ∃ x ∈ A, ∃ y ∈ A, profile U A D x ≠ profile U A D y) : 8 ≤ D.card := by
  classical
  by_contra! small
  obtain ⟨x,hx,y,hy,hxy⟩ := mixed
  have ne : x ≠ y := fun e => hxy (e ▸ rfl)
  have eqA : A = {x,y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hx, hy]
    · simp [sizeA, ne]
  have singles := profile_sum_le_singletons U A D
  have sumprofiles : ∑ z ∈ A, (profile U A D z).card =
      (profile U A D x).card + (profile U A D y).card := by
    conv_lhs => arg 1; rw [eqA]
    simp [ne]
  rw [sumprofiles] at singles
  let others := D.filter (fun F => ¬ (F ∩ A).card = 1)
  have total := D.card_filter_add_card_filter_not (fun F => (F ∩ A).card = 1)
  change _ + others.card = _ at total
  obtain ⟨F,hF,inter⟩ := differing_profiles_witness st sub hx hy hxy
  have other : F ∈ others :=
    Finset.mem_filter.mpr ⟨hF, by simp [inter, Finset.card_pair ne]⟩
  have pos := Finset.card_pos.mpr (show others.Nonempty from ⟨_,other⟩)
  have lx := lower x hx
  have ly := lower y hy
  have only : others = {F} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr other)
    simp only [Finset.card_singleton]
    omega
  have hit (G) (hG : G ∈ D) : ¬ Disjoint G A := by
    intro hdis
    have hg := Finset.disjoint_iff_inter_eq_empty.mp hdis
    have oth : G ∈ others := Finset.mem_filter.mpr ⟨hG, by simp [hg]⟩
    rw [only, Finset.mem_singleton] at oth
    subst G
    simp [inter] at hg
  obtain ⟨ht,hs⟩ := old x hx
  have cc (R : Finset α) (hR : R ∈ profile U A D x) : R.card + 1 = k := by
    obtain ⟨out,hD⟩ := mem_profile_iff.mp hR
    have nx : x ∉ R := fun h => (Finset.mem_sdiff.mp (out h)).2 hx
    simpa [nx] using (uni _ hD).2
  have ct := cc t ht
  have cs := cc s hs
  have cards : t.card = s.card := by omega
  obtain ⟨hty,hsy⟩ := old y hy
  apply hxy
  exact (exceptional_profile st hx hv ht hs hne vt vs cards (by omega) hit).trans
    (exceptional_profile st hy hv hty hsy hne vt vs cards (by omega) hit).symm

end FixingExtremum
