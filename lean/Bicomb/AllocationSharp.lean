module

public import Bicomb.AllocationBranch

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

theorem sharp_mass (x : Labels) (q : Hierarchy → Prop) :
    mass sharpLaw x q = (8/25) * mass fairAllocation x q + (17/25) * mass combLaw x q := by
  unfold mass sharpLaw
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hq : q h <;> simp [hq]

theorem sharp_probability : ProbabilityLaw sharpLaw := by
  intro x hx
  refine ⟨fun h => ?_, fun h hb => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (by norm_num) ((fair_probability x hx).1 h))
      (mul_nonneg (by norm_num) ((comb_probability x hx).1 h))
  · simp [sharpLaw, (fair_probability x hx).2.1 h hb, (comb_probability x hx).2.1 h hb]
  · rw [sharp_mass, (fair_probability x hx).2.2, (comb_probability x hx).2.2]
    norm_num

theorem sharp_support : BicombSupport sharpLaw := by
  intro x hx h hn
  by_cases hf : fairAllocation x h = 0
  · exact comb_support x hx h (fun hc => hn (by simp [sharpLaw, hf, hc]))
  · exact fair_support x hx h hf

theorem sharp_exchangeable : Exchangeable sharpLaw := by
  intro x hx h σ
  rw [sharpLaw, sharpLaw, fair_exchangeable x hx h σ, comb_exchangeable x hx h σ]

theorem sharp_sampling : SamplingConsistent sharpLaw := by
  intro x s hs hsx t
  rw [sharp_mass, fair_sampling x s hs hsx t, comb_sampling x s hs hsx t, sharpLaw]

theorem sharp_branch_four : bMass sharpLaw (Finset.range 4) = 3/25 := by
  change mass sharpLaw _ _ = _
  rw [sharp_mass]
  change 8/25 * bMass fairAllocation _ + 17/25 * bMass combLaw _ = _
  rw [fair_branch_four, comb_branch_mass]
  norm_num

theorem sharp_branch_six : bMass sharpLaw (Finset.range 6) = 1/4 := by
  change mass sharpLaw _ _ = _
  rw [sharp_mass]
  change 8/25 * bMass fairAllocation _ + 17/25 * bMass combLaw _ = _
  rw [fair_branch_six, comb_branch_mass]
  norm_num

/-- The mixture satisfies the six-leaf equation and fails the seven-leaf equation. -/
theorem sharp_residual :
    let p := profileOf sharp_probability sharp_exchangeable sharp_sampling sharp_support
    p.b 4 = 3/25 ∧ p.u 6 2 = 3/20 ∧ p.residual 6 = 0 ∧ p.residual 7 = 3/125 := by
  let p := profileOf sharp_probability sharp_exchangeable sharp_sampling sharp_support
  have h₄ : p.b 4 = 3/25 := sharp_branch_four
  have h₆ : p.b 6 = 1/4 := sharp_branch_six
  have h₅ := p.five.1
  have h := p.lose 6 (by decide)
  norm_num at h
  have hu : p.u 6 2 = 3/20 := by linarith
  refine ⟨h₄, hu, ?_, ?_⟩
  · have e := p.residual_six
    rw [h₄, hu] at e
    change p.residual 6 = 0
    linarith
  · have e := p.residual_seven
    rw [h₄, hu] at e
    change p.residual 7 = 3/125
    linarith

end Bicomb
