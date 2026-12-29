module

public import BlobAmplification.NoiseDefs
public import BlobAmplification.Errors

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

variable {L R F : Finset α} {T : Table α}

theorem SplitTable.symm (h : SplitTable L R T) : SplitTable R L T := by
  intro q hq X hx
  exact h q (by simpa [union_comm] using hq) X (by simpa [or_comm] using hx)

theorem minority (hd : Disjoint L R) (hu : F ⊆ L ∪ R)
    (hl : (F ∩ L).card = 3) (hr : (F ∩ R).card = 2)
    {a : α} (ha : a ∈ F) (hb : F.erase a ∈ polytomySeeds L R) :
    a ∈ F ∩ R := by
  rcases mem_union.mp (hu ha) with h | h
  · have h' : (F.erase a ∩ L).card = 2 := by
      rw [erase_inter,card_erase_of_mem (mem_inter.mpr ⟨ha,h⟩),hl]
    have haR : a ∉ F ∩ R := fun m => disjoint_left.mp hd h (mem_inter.mp m).2
    have h'' : (F.erase a ∩ R).card = 2 := by rw [erase_inter, erase_eq_of_notMem haR,hr]
    have h3 := (mem_filter.mp hb).2
    omega
  exact mem_inter.mpr ⟨ha,h⟩

theorem protected_pair (hd : Disjoint L R) (ht : SplitTable L R T)
    (hu : F ⊆ L ∪ R) (hf : F.card = 5)
    (hl : (F ∩ L).card = 3) (hr : (F ∩ R).card = 2) {a b c : α}
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b)
    (hqa : F.erase a ∈ polytomySeeds L R)
    (hqb : F.erase b ∈ polytomySeeds L R)
    (hc : c ∈ F) (hca : c ≠ a) (hcb : c ≠ b) :
    F.erase c ∉ polytomySeeds L R ∧ ({a,b} : Finset α) ∈ T (F.erase c) := by
  have hpa := minority hd hu hl hr ha hqa
  have hpb := minority hd hu hl hr hb hqb
  have he : ({a,b} : Finset α) = F ∩ R :=
    eq_of_subset_of_card_le (insert_subset hpa (singleton_subset_iff.mpr hpb))
      (by simp [hr,hab])
  have hn : c ∉ F ∩ R := by simp [← he,hca,hcb]
  have hi : F.erase c ∩ R = F ∩ R := by rw [erase_inter,erase_eq_of_notMem hn]
  refine ⟨fun h => hn (minority hd hu hl hr hc h), ?_⟩
  rw [he,← hi]
  exact ht _ (mem_powersetCard.mpr ⟨(erase_subset _ _).trans hu,
    by rw [card_erase_of_mem hc,hf]⟩) R (by simp) (by rw [hi,hr])

/-- `thm:noise` The true unresolved rows are closed for the correct split table. -/
theorem polytomy_closed (hd : Disjoint L R) (ht : SplitTable L R T) :
    Closed (L ∪ R) T (polytomySeeds L R) := by
  intro F hu hf a ha b hb hab hqa hqb hw q hq
  obtain ⟨hqF,hq4⟩ := mem_powersetCard.mp hq
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hqF.trans hu,hq4⟩,?_⟩
  by_contra bad
  have htotal := split_card hd hu
  have hqtotal := split_card hd (hqF.trans hu)
  have hl := card_le_card (inter_subset_inter hqF (Subset.refl L))
  have hr := card_le_card (inter_subset_inter hqF (Subset.refl R))
  obtain ⟨c,hc,hca,hcb,hw⟩ := hw
  have absurd : F.erase c ∉ polytomySeeds L R ∧ ({a,b} : Finset α) ∈ T (F.erase c) := by
    by_cases hh : (F ∩ R).card ≤ 2
    · exact protected_pair hd ht hu hf (by omega) (by omega) ha hb hab hqa hqb hc hca hcb
    rw [polytomySeeds_comm] at hqa hqb ⊢
    exact protected_pair hd.symm ht.symm (by rwa [union_comm]) hf (by omega) (by omega)
      ha hb hab hqa hqb hc hca hcb
  exact hw.elim absurd.1 (fun h => h absurd.2)
theorem single_error (T : Table α) (hd : Disjoint L R)
    {q : Finset α} (hq : q ∈ resolved L R) :
    closure (L ∪ R) T (insert q (polytomySeeds L R)) = quartets (L ∪ R) := by
  obtain ⟨hq,hout⟩ := mem_sdiff.mp hq
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hq
  have h := split_card hd hsub
  have hsmall : (q ∩ L).card < 3 ∧ (q ∩ R).card < 3 := by
    simpa [polytomySeeds,hq] using hout
  obtain ⟨a,b,hab,hl⟩ := card_eq_two.mp (show (q ∩ L).card = 2 by omega)
  obtain ⟨d,e,hde,hr⟩ := card_eq_two.mp (show (q ∩ R).card = 2 by omega)
  have ha : a ∈ L := (mem_inter.mp (show a ∈ q ∩ L by simp [hl])).2
  have hb : b ∈ L := (mem_inter.mp (show b ∈ q ∩ L by simp [hl])).2
  have hdR : d ∈ R := (mem_inter.mp (show d ∈ q ∩ R by simp [hr])).2
  have heR : e ∈ R := (mem_inter.mp (show e ∈ q ∩ R by simp [hr])).2
  have he : q = {a,b,d,e} := by
    rw [← split_cover hsub,hl,hr]
    ext
    simp [or_left_comm]
  rw [he]
  exact one_false_seed_saturates T hd ha hb hdR heR hab hde

/-- `thm:noise` Under the correct resolutions collapse occurs exactly when an error occurs. -/
theorem collapse_iff (hd : Disjoint L R) (ht : SplitTable L R T)
    (hl : 2 ≤ L.card) (hr : 2 ≤ R.card) {S : Finset (Finset α)} (hs : S ⊆ resolved L R) :
    closure (L ∪ R) T (polytomySeeds L R ∪ S) = quartets (L ∪ R) ↔ S ≠ ∅ := by
  constructor
  · rintro hfull rfl
    rw [union_empty] at hfull
    have hsub := closure_least (Subset.refl _) (polytomy_closed hd ht)
    rw [hfull] at hsub
    have h := missing_count hd
    rw [sdiff_eq_empty_iff_subset.mpr hsub, card_empty] at h
    exact (Nat.mul_pos (Nat.choose_pos hl) (Nat.choose_pos hr)).ne h
  intro hne
  obtain ⟨q,hq⟩ := ne_empty_iff_nonempty.mp hne
  have h := closure_mono (U := L ∪ R) (T := T)
    (insert_subset (mem_union_right (polytomySeeds L R) hq) subset_union_left)
  rw [single_error T hd (hs hq)] at h
  exact Subset.antisymm (fun _ hq => (mem_closure_iff.mp hq).1) h

/-- `thm:noise` Independent inclusion probabilities define normalized weights. -/
theorem mass_total (E : Finset (Finset α)) (p : Finset α → ℝ) :
    ∑ S ∈ E.powerset, errorMass E p S = 1 := by
  unfold errorMass
  rw [← prod_add p (fun q => 1 - p q)]
  simp

/-- `thm:noise` The collapse probability allows different independent error rates. -/
theorem collapse_probability (hd : Disjoint L R) (ht : SplitTable L R T)
    (hl : 2 ≤ L.card) (hr : 2 ≤ R.card) (p : Finset α → ℝ) :
    collapseMass L R T p = 1 - ∏ q ∈ resolved L R, (1 - p q) := by
  let E := resolved L R
  unfold collapseMass
  let f (S : Finset (Finset α)) :=
    if closure (L ∪ R) T (polytomySeeds L R ∪ S) = quartets (L ∪ R)
    then errorMass E p S else 0
  have he : ∑ S ∈ E.powerset, (f S + (if S = ∅ then errorMass E p S else 0)) = 1 := by
    rw [← mass_total E p]
    apply sum_congr rfl
    intro S hs
    unfold f
    simp only [collapse_iff hd ht hl hr (mem_powerset.mp hs)]
    by_cases h : S = ∅ <;> simp [h]
  rw [sum_add_distrib] at he
  have h0 : ∑ S ∈ E.powerset, (if S = ∅ then errorMass E p S else 0) =
      ∏ q ∈ E, (1 - p q) := by simp [errorMass]
  rw [h0] at he
  exact eq_sub_of_add_eq he

/-- `thm:noise` A common error rate gives the power formula. -/
theorem common_error_rate (hd : Disjoint L R) (ht : SplitTable L R T)
    (hl : 2 ≤ L.card) (hr : 2 ≤ R.card) (p : ℝ) :
    collapseMass L R T (fun _ => p) =
      1 - (1 - p)^(L.card.choose 2 * R.card.choose 2) := by
  rw [collapse_probability hd ht hl hr,prod_const, resolved, missing_count hd]

end BlobAmplification
