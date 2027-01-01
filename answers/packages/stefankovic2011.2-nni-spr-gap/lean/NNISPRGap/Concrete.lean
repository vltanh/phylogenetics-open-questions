module

public import NNISPRGap.Example
public import NNISPRGap.Polynomial
public import NNISPRGap.MainResult

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

/-- **Main theorem** (`thm:main`). Explicit separation for the full five-taxon mixture and both weight rules, including the joint sample bound and Metropolis transitions. -/
theorem five_taxa :
    ∃ G : Construction Row Branch Observed Split 5, explicitFive G ∧
    ∀ L : ℝ, 1000000 ≤ L →
      (∀ μ : Row → Measure (Branch → ℝ), (∀ x, prior (μ x)) →
        ∀ᶠ N : ℕ in Filter.atTop, failure G L μ N ≤
          Real.exp (-((N:ℝ)*Real.exp (-L))/(20000000000*5))) ∧
      (∀ N : ℕ, 100000000000*(5:ℝ)^2 ≤ (N:ℝ)*Real.exp (-L) →
        failure G L (fun _ => uniformJC Branch) N ≤
          Real.exp (-((N:ℝ)*Real.exp (-L))/(20000000000*5))) := by
  obtain ⟨G,hG⟩ := five_geometry
  refine ⟨G,hG,?_⟩
  intro L hL
  have hs : ((5:ℕ):ℝ) ≤ Real.exp (L/100000) := by
    norm_num
    linarith [Real.add_one_le_exp (L/100000)]
  constructor
  · intro μ hμ
    simpa only [Nat.cast_ofNat] using fixed_separation G le_rfl hL hs hμ
  · intro N hN
    have hN' : (100000000000:ℝ) * ((5:ℕ):ℝ)^2 ≤ N * Real.exp (-L) := by
      simpa only [Nat.cast_ofNat] using hN
    simpa only [Nat.cast_ofNat] using joint_separation G le_rfl hL hs hN'


end NNISPRGap
