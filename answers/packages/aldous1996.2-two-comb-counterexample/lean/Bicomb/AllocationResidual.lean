module

public import Bicomb.AllocationSymmetry

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {p : Law} {x c : Labels}

theorem rootError_congr (he : Exchangeable p) (hx : x.Nonempty)
    {d : Labels} (hc : c ⊆ x) (hd : d ⊆ x) (hcard : c.card = d.card) :
    rootError p x c = rootError p x d := by
  obtain ⟨σ, hx', hc', hs'⟩ := Allocation.change_group hc hd hcard
  have ha := Allocation.mass_image he hx σ (fun h => c.image σ ∈ h ∧
    branching ((x \ c).image σ) (restrictTree h ((x \ c).image σ)))
  have hb := Allocation.mass_image he hx σ (fun h => c.image σ ∈ h)
  simp only [Allocation.clade_image, Allocation.restrict_image, branching_image] at ha hb
  rw [hx', hc', hs'] at ha
  rw [hx', hc'] at hb
  rw [rootError, rootError, ha, hb, bMass_congr he (x := x \ c) (y := x \ d) (by
    rw [Finset.card_sdiff_of_subset hc, Finset.card_sdiff_of_subset hd, hcard])]

/-- The averaged equation is the equation for any prescribed pair, scaled by the
number of possible pairs. -/
theorem residual_prescribed_pair (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p)
    (hx : 3 ≤ x.card) (hc : c ⊆ x) (h₂ : c.card = 2) :
    (profileOf hp he hs hb).residual x.card =
      (x.card.choose 2 : ℝ) * rootError p x c := by
  have hxn : x.Nonempty := Finset.card_pos.mp (by omega)
  have hconst : (∑ a ∈ x.powersetCard 2, rootError p x a) =
      (x.card.choose 2 : ℝ) * rootError p x c := by
    rw [Finset.sum_eq_card_nsmul (b := rootError p x c) ?_, nsmul_eq_mul,
      Finset.card_powersetCard]
    intro a ha
    obtain ⟨hsub, hs'⟩ := Finset.mem_powersetCard.mp ha
    exact rootError_congr he hxn hsub hc (hs'.trans h₂.symm)
  change 2 * bMass p (Finset.range x.card) - sideMass p (Finset.range x.card) 2 -
      sideMass p (Finset.range x.card) 3 - (1 + bMass p (Finset.range x.card)) *
      bMass p (Finset.range (x.card-2)) = _
  rw [← hconst, bMass_congr he (Finset.card_range x.card), sideMass_congr he
    (Finset.card_range x.card), sideMass_congr he (Finset.card_range x.card),
    ← survive_average hb hx, ← cherries_average hp hb hx, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨hsub, hs'⟩ := Finset.mem_powersetCard.mp ha
  rw [rootError, bMass_congr he (x := x \ a) (y := Finset.range (x.card-2)) (by
    rw [Finset.card_sdiff_of_subset hsub, hs', Finset.card_range])]

theorem test_of_residual_zero (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) (hx : 3 ≤ x.card)
    (hz : (profileOf hp he hs hb).residual x.card = 0) : RootPairTest p x := by
  intro c hc
  obtain ⟨hsub, h₂⟩ := Finset.mem_powersetCard.mp hc
  rw [residual_prescribed_pair hp he hs hb hx hsub h₂] at hz
  have hpos : (0 : ℝ) < (x.card.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hpos.ne')

end Bicomb
