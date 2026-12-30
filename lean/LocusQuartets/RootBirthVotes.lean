module

public import LocusQuartets.RootBirthWitness

@[expose] public section

namespace LocusQuartets.Root.Birth

variable {m S : ℕ} {u : Pick} {t : Tree} {s : Split}

theorem tags_maternal (ht : t.On m) :
    tripleTags (maternal S) u t = tripleTags (birth S) u t := by
  induction ht with
  | leaf => rfl
  | @join k i j l r _ hd _ hl hr ihl ihr =>
    rw [← hl.mask_eq, ← hr.mask_eq] at hd
    have he : spec (maternal S) l.mask r.mask = spec (birth S) l.mask r.mask :=
      Bool.eq_iff_iff.mpr ((spec_maternal hd).trans (spec_birth hd).symm)
    simp only [tripleTags,he,ihl,ihr]

theorem ballot_maternal (ht : t.On m) :
    ballot (maternal S) u t = ballot (birth S) u t := by
  rw [ballot,ballot,tags_maternal ht]

private theorem mothers_subset (hm : lineages 31 ⊆ lineages m) (ht : t.On m) (s : Split) :
    eligibleCopies (maternal S) s t ⊆ eligibleCopies (birth S) s t := by
  intro u hu
  rw [mem_eligible,ht.mask_eq,mothers_only hm,ballot_maternal ht] at hu
  rw [mem_eligible,ht.mask_eq,hu.1]
  exact ⟨mothers_mem hm,hu.1 ▸ hu.2⟩

/-- Every maternal vote belongs to the full score, including when other
choices are identified with it by agglomeration. -/
theorem maternal_le (hm : lineages 31 ⊆ lineages m) (ht : t.On m) (agg : Bool) (s : Split) :
    score (maternal S) agg s t 0 1 ≤ score (birth S) agg s t 0 1 := by
  cases agg
  · rw [score_exclusion ht,score_exclusion ht]
    exact Finset.card_le_card (mothers_subset hm ht s)
  · rw [score_locus ht,score_locus ht]
    exact Finset.card_le_card (Finset.image_mono (fun u => addressOf u t) (mothers_subset hm ht s))

theorem maternal_eq (hm : lineages 31 ⊆ lineages m) (ht : t.On m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (hne : s ≠ .xy ∨ 2 ∈ lineages S ∨ 3 ∈ lineages S) (agg : Bool) :
    score (birth S) agg s t 0 1 = score (maternal S) agg s t 0 1 := by
  have he : eligibleCopies (birth S) s t = eligibleCopies (maternal S) s t := by
    refine Finset.Subset.antisymm ?_ (mothers_subset hm ht s)
    intro u hu
    rw [mem_eligible,ht.mask_eq] at hu
    obtain ⟨hc,x,h⟩ := hu
    rw [mem_eligible,ht.mask_eq,mothers_only hm,ballot_maternal ht]
    exact ⟨(only_mothers ht hx hy hne hc h).1,x,h⟩
  cases agg
  · rw [score_exclusion ht,score_exclusion ht,he]
  · rw [score_locus ht,score_locus ht,locusClasses,locusClasses,he]

theorem score_vanish (ht : t.On m) (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (hne : s ≠ .xy ∨ 2 ∈ lineages S ∨ 3 ∈ lineages S) (agg : Bool)
    (hf : ¬ ((Free 1 2 t ∨ Free 0 3 t) ∧ (Free 1 3 t ∨ Free 0 2 t))) :
    score (birth S) agg s t 0 1 = 0 := by
  have he : eligibleCopies (birth S) s t = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro u hu
    rw [mem_eligible,ht.mask_eq] at hu
    obtain ⟨hc,x,h⟩ := hu
    exact hf (only_mothers ht hx hy hne hc h).2
  cases agg
  · rw [score_exclusion ht,he,Finset.card_empty]
  · rw [score_locus ht,locusClasses,he,Finset.image_empty,Finset.card_empty]

end LocusQuartets.Root.Birth
