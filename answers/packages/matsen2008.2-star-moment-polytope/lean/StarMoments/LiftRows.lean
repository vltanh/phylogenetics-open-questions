module

public import StarMoments.StepRows
public import StarMoments.BalanceJump

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

variable {R U X T : Subsets n} {k : ℕ}
  {p q : Profile n} {a : Subsets n → Fin n}

theorem free_projection (hu : Disjoint R U) (ht : T ⊆ U) : U ∩ (R ∪ T) = T := by
  rw [Finset.inter_union_distrib_left, Finset.disjoint_iff_inter_eq_empty.mp hu.symm,
    Finset.empty_union,Finset.inter_eq_right.mpr ht]

theorem core_join (hu : Disjoint R U) (ht : T ⊆ U) (hx : X ⊆ R ∪ T) (hr : R ⊆ X) :
    X.card = R.card + (U ∩ X).card := by
  have he : R ∪ (U ∩ X) = X := by
    apply Finset.Subset.antisymm (Finset.union_subset hr Finset.inter_subset_right)
    intro j hj
    rcases Finset.mem_union.mp (hx hj) with m|m
    · exact Finset.mem_union_left _ m
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ht m,hj⟩)
  exact (congrArg Finset.card he.symm).trans (Finset.card_union_of_disjoint
    (Finset.disjoint_of_subset_right Finset.inter_subset_left hu))

theorem restrict_tip (hu : Disjoint R U) (ha : ∀ T, a T ∈ R)
    (ht : T ∈ U.powersetCard (k+3)) (h : tipLayer R U (k+3) a p)
    (hx : X ⊆ R ∪ T) (hp : 0 < attach R U k p X) :
    X.card + 3 = (R ∪ T).card ∨ X.card + 2 = (R ∪ T).card ∨ X = R.erase (a T) ∪ T := by
  obtain ⟨ht,hc⟩ := Finset.mem_powersetCard.mp ht
  have he := free_projection hu ht
  have hs : U ∩ X ⊆ T := by
    rw [← he]
    exact Finset.subset_inter Finset.inter_subset_left
      (Finset.Subset.trans Finset.inter_subset_right hx)
  have hle := (Finset.card_le_card hs).trans hc.le
  rcases hle.eq_or_lt with hg|hg
  · have ht' := Finset.eq_of_subset_of_card_le hs (hc.trans hg.symm).le
    have hr : ¬ R ⊆ X := fun hr => hp.ne' (attach_cancel h X hr hg)
    have hv : R.erase (a T) ⊆ X := by
      by_contra nh
      rw [attach,h.2.2.2 X hg,ht',ite_eq_right nh] at hp
      simp [tier,level,hr] at hp
    have hm : a T ∉ X := fun hm => hr (by
      simpa [Finset.insert_erase (ha T)] using Finset.insert_subset hm hv)
    exact Or.inr (Or.inr (Finset.Subset.antisymm (by
      intro i hi
      rcases Finset.mem_union.mp (hx hi) with m|m
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun hi' => hm (hi' ▸ hi),m⟩)
      exact Finset.mem_union_right _ m)
      (Finset.union_subset hv (by rw [← ht']; exact Finset.inter_subset_right))))
  · rw [attach,h.2.2.1 X hg,mul_zero,add_zero] at hp
    have hr : R ⊆ X := by
      by_contra nh
      simp [tier,level,nh] at hp
    have hlo : k ≤ (U ∩ X).card := by
      by_contra! hh
      simp [tier,level,hr,Nat.choose_eq_zero_of_lt hh,
        Nat.choose_eq_zero_of_lt (show (U ∩ X).card < k+2 by omega),
        Nat.choose_eq_zero_of_lt (show (U ∩ X).card < k+4 by omega)] at hp
    have hne : (U ∩ X).card ≠ k+2 := fun hh => hp.ne' (tier_at_two R U X hh)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right ht hu),hc,
      core_join hu ht hx hr]
    omega

/-- `lem:propagate` Support containment and positive weights at one size force the assigned deletions at the next size. -/
theorem lift_layer (hu : Disjoint R U) (he : Even (R.card+k))
    (ha : ∀ T, a T ∈ R) (h : tipLayer R U (k+3) a p)
    (h0 : ∀ X, 0 ≤ q X) (hq : parityRows q)
    (hs : supportedOn (R ∪ U) q (attach R U k p)) (hh : hitsLayer R U k q) :
    ∀ T ∈ U.powersetCard (k+3), 0 < q (R.erase (a T) ∪ T) := by
  intro T ht
  obtain ⟨ht',hc⟩ := Finset.mem_powersetCard.mp ht
  have hb := Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right ht' hu)
  have ho : ¬ Even (R ∪ T).card := by rw [Nat.even_iff] at he ⊢; omega
  apply force_step h0 hq ho
  · intro X hx hp
    exact restrict_tip hu ha ht h hx
      (hs X (Finset.Subset.trans hx (Finset.union_subset_union (Finset.Subset.refl R) ht')) hp)
  obtain ⟨W,hw,hwc⟩ := Finset.exists_subset_card_eq (show k ≤ T.card by omega)
  have hw' := Finset.Subset.trans hw ht'
  refine ⟨R ∪ W,Finset.union_subset_union (Finset.Subset.refl R) hw,
    hh W (Finset.mem_powersetCard.mpr ⟨hw',hwc⟩),?_⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hw' hu)]
  omega

/-- `lem:propagate` Dropping the chosen core point restricts support to the next row. -/
theorem descend_support {j : Fin n} (hu : Disjoint R U) (hj : j ∈ R)
    (hs : supportedOn (R ∪ U) q (attach R U k p)) :
    supportedOn (R.erase j ∪ U) q p := by
  intro X hx hv
  have hr : ¬R ⊆ X := by
    intro h
    rcases Finset.mem_union.mp (hx (h hj)) with hm|hm
    · exact (Finset.mem_erase.mp hm).1 rfl
    exact Finset.disjoint_left.mp hu hj hm
  have hp := hs X (Finset.Subset.trans hx
    (Finset.union_subset_union_left (Finset.erase_subset j R))) hv
  simp only [attach,tier,level,ite_eq_right hr,mul_zero,sub_zero,zero_add] at hp
  exact pos_of_mul_pos_right hp (by unfold bridge; positivity)

end StarMoments
