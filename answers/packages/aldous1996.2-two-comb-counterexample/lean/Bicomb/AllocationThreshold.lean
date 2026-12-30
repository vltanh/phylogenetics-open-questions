module

public import Bicomb.AllocationOrbit
public import Bicomb.AllocationPositive

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {p : Law} {x c : Labels}

theorem rootError_of_eliminate (h : Eliminate p x c) : rootError p x c = 0 :=
  sub_eq_zero.mpr (eliminate_event h (branching (x \ c)))

theorem rootError_small (p : Law) (hn : (x \ c).card < 4) : rootError p x c = 0 := by
  rw [rootError, small_root p hn, mul_zero, sub_zero]
  refine Finset.sum_eq_zero fun h _ => ?_
  have hb : ¬ branching (x \ c) (restrictTree h (x \ c)) := by
    rintro ⟨a, ha, _, hk, hl⟩
    have hs := Finset.mem_powerset.mp (Finset.mem_powerset.mp (restriction_space h (x \ c)) ha)
    rw [Finset.card_sdiff_of_subset hs] at hl
    omega
  simp [hb]

/-- On samples through six leaves, all labelled tests reduce to the six-leaf
scalar equation. -/
theorem through_six_iff (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) :
    (∀ x c : Labels, x.card ≤ 6 → c.Nonempty → c ⊂ x → Eliminate p x c) ↔
      (profileOf hp he hs hb).residual 6 = 0 := by
  constructor
  · intro ht
    apply residual_zero hp he hs hb (by decide)
    intro c hc
    obtain ⟨hsub, h₂⟩ := Finset.mem_powersetCard.mp hc
    have hlt : c ⊂ Finset.range 6 := Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun e => by rw [e, Finset.card_range] at h₂; omega⟩
    exact sub_eq_zero.mp (rootError_of_eliminate
      (ht _ _ (by decide) (Finset.card_pos.mp (by omega)) hlt))
  · intro hz x c h₆ hc hlt
    by_cases h₁ : c.card = 1
    · exact hp.singleton_elimination hs h₁ hlt
    have hcard := Finset.card_pos.mpr hc
    have hsize := Finset.card_sdiff_of_subset hlt.1
    apply Allocation.eliminate_of_root hp he hs hb hlt (by omega)
      (clade_positive hp he hs hc hlt.1)
    by_cases h : (x \ c).card < 4
    · exact rootError_small p h
    have hz' : (profileOf hp he hs hb).residual x.card = 0 := by
      rw [show x.card = 6 by omega, hz]
    exact sub_eq_zero.mpr ((test_of_residual_zero hp he hs hb (by omega) hz') c
      (Finset.mem_powersetCard.mpr ⟨hlt.1, by omega⟩))

theorem sharp_through_six (x c : Labels) (hn : x.card ≤ 6) (hc : c.Nonempty) (hp : c ⊂ x) :
    Eliminate sharpLaw x c :=
  (through_six_iff sharp_probability sharp_exchangeable sharp_sampling sharp_support).mpr
    sharp_residual.2.2.1 x c hn hc hp

theorem sharp_error_seven (x c : Labels) (hn : x.card = 7) (hc : c.card = 2) (hp : c ⊆ x) :
    rootError sharpLaw x c = 1/875 := by
  have e := residual_prescribed_pair sharp_probability sharp_exchangeable sharp_sampling
    sharp_support (by omega) hp hc
  rw [hn, sharp_residual.2.2.2, show Nat.choose 7 2 = 21 by decide] at e
  norm_num at e
  linarith

theorem sharp_fails_seven (x c : Labels) (hn : x.card = 7) (hc : c.card = 2) (hp : c ⊆ x) :
    ¬ Eliminate sharpLaw x c := by
  intro h
  have hz := rootError_of_eliminate h
  rw [sharp_error_seven x c hn hc hp] at hz
  norm_num at hz

/-- An infinite exchangeable sampling-consistent family passes every group test
through six leaves but fails on every prescribed pair among seven leaves. -/
theorem sharp_threshold :
    ProbabilityLaw sharpLaw ∧ Exchangeable sharpLaw ∧ SamplingConsistent sharpLaw ∧
      BicombSupport sharpLaw ∧ bMass sharpLaw (Finset.range 4) = 3/25 ∧
      (∀ x c : Labels, x.card ≤ 6 → c.Nonempty → c ⊂ x → Eliminate sharpLaw x c) ∧
      (∀ x c : Labels, x.card = 7 → c.card = 2 → c ⊆ x → ¬ Eliminate sharpLaw x c) :=
  ⟨sharp_probability, sharp_exchangeable, sharp_sampling, sharp_support,
    sharp_branch_four, sharp_through_six, sharp_fails_seven⟩

end Bicomb
