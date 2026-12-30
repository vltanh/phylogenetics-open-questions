module

public import LocusQuartets.KingmanCopies
public import LocusQuartets.TailSlots

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

open Root

variable {p : Pattern} {m i j k n d : ℕ} {ι : Type} [Fintype ι] {assign : ι → ℕ}

/-- The carrier assignment sends each physical copy of the exceptional
species to its lineage at the species root. -/
def multiplicity (assign : ι → ℕ) (a : ℕ) : ℕ :=
  (Finset.univ.filter fun x => assign x = a).card

theorem multiplicity_pos (ha : Finset.univ.image assign = carriers p m)
    (a : ℕ) (hx : a ∈ carriers p m) : 0 < multiplicity assign a := by
  rw [← ha] at hx
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

theorem multiplicity_total (ha : Finset.univ.image assign = carriers p m) :
    ∑ a ∈ carriers p m, multiplicity assign a = Fintype.card ι := by
  rw [← ha]
  exact (Finset.card_eq_sum_card_image assign Finset.univ).symm

theorem Ordinary.assigned_exclusion (h : Ordinary p m i j k)
    (ha : Finset.univ.image assign = carriers p m) (s : Split) {t : Tree} (ht : t.On m) :
    copyScore p m i j k (multiplicity assign) false s t =
      ∑ x, if (ballot p (assign x,i,j,k) t).map Prod.snd = some s then 1 else 0 := by
  rw [h.copyScore_eq (multiplicity_pos ha) false s ht, h.weighted_votes _ s ht]
  have hm (x : ι) (hx : x ∈ Finset.univ) : assign x ∈ carriers p m := by
    rw [← ha]
    exact Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro a _
  have he : (∑ x with assign x = a,
      if (ballot p (assign x,i,j,k) t).map Prod.snd = some s then (1:ℕ) else 0) =
      ∑ x with assign x = a,
        if (ballot p (a,i,j,k) t).map Prod.snd = some s then 1 else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [he, Finset.sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rfl

/-- A realized locus population and the assignment of its exceptional
copies to root lineages determine a bounded cyclic report. This includes
extinction and nested duplications, allowing unequal carrier weights. -/
theorem Ordinary.assigned_menu {l : Slots.Population d} (h : Ordinary p m i j k)
    (hl : Slots.Reachable d n l) (x : Fin d) (assign : Fin (Slots.copies x l) → ℕ)
    (ha : Finset.univ.image assign = carriers p m) (agg : Bool) :
    ∃ r : Menu n, ∀ f, r.run f = testScores m (copyScore p m i j k (multiplicity assign) agg) .xy .xz f ∧
      r.cycle f = testScores m (copyScore p m i j k (multiplicity assign) agg) .xy .xz f := by
  refine h.copy_menu (multiplicity_pos ha) ?_ agg
  rw [multiplicity_total ha, Fintype.card_fin]
  exact hl.copies_le x

end LocusQuartets.Kingman
