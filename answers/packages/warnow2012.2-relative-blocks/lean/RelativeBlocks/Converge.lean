module
public import RelativeBlocks.Copies
public import RelativeBlocks.Cauchy

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

lemma polarization {Ω : Type*} (X Y : ℕ → Ω → ℝ) (k b : ℕ) (w : Ω) :
    (ideal (X+Y) k b w - ideal X k b w - ideal Y k b w)/2 =
      dotBins b (block X k b w) (block Y k b w) := by
  simp only [ideal,energy,block,dotBins,Pi.add_apply,sum_add_distrib,← sum_sub_distrib,sum_div]
  exact sum_congr rfl fun _ _ => by ring

lemma ideal_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ} {a d c : ℝ} (h : pairLaw μ X Y a d c)
    (B : ℕ → Ω → ℕ) (g : ℕ) (hB : ∀ᶠ p in highProb μ, B p.1 p.2 ∈ gridSet g p.1) :
    Tendsto (fun p : ℕ × Ω => ideal X p.1 (B p.1 p.2) p.2 / p.1) (highProb μ) (𝓝 a) ∧
    Tendsto (fun p : ℕ × Ω => ideal Y p.1 (B p.1 p.2) p.2 / p.1) (highProb μ) (𝓝 d) ∧
    Tendsto (fun p : ℕ × Ω =>
      dotBins (B p.1 p.2) (block X p.1 (B p.1 p.2) p.2) (block Y p.1 (B p.1 p.2) p.2) / p.1)
      (highProb μ) (𝓝 c) := by
  obtain ⟨_,_,_,hx,hy,hz⟩ := pair_families h
  have h1 := selected_ideal hx B g hB
  have h2 := selected_ideal hy B g hB
  have h3 := selected_ideal hz B g hB
  refine ⟨h1,h2,?_⟩
  have hn := ((h3.sub h1).sub h2).div_const 2
  rw [show (a+d+2*c-a-d)/2 = c by ring] at hn
  refine hn.congr' (Eventually.of_forall fun p => ?_)
  simp only [← polarization]
  ring

/-- `thm:convergence` Consistency of both measured energies and the measured cross sum. -/
theorem measured_limits {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P Q : ℕ → Ω → ℕ) (Y Z : ℕ → Ω → ℝ) (a d c : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hp : signModel μ P Y) (hq : signModel μ Q Z) (hx : lengthLaw μ P a) (hy : lengthLaw μ Q d)
    (h : pairLaw μ (family P Y) (family Q Z) a d c)
    (B : ℕ → Ω → ℕ) (g : ℕ) (hB : ∀ᶠ p in highProb μ, B p.1 p.2 ∈ gridSet g p.1) :
    Tendsto (fun p : ℕ × Ω =>
      energy (B p.1 p.2) (measured P Y p.1 (B p.1 p.2) p.2) / p.1) (highProb μ) (𝓝 a) ∧
    Tendsto (fun p : ℕ × Ω =>
      energy (B p.1 p.2) (measured Q Z p.1 (B p.1 p.2) p.2) / p.1) (highProb μ) (𝓝 d) ∧
    Tendsto (fun p : ℕ × Ω =>
      dotBins (B p.1 p.2) (measured P Y p.1 (B p.1 p.2) p.2)
        (measured Q Z p.1 (B p.1 p.2) p.2) / p.1) (highProb μ) (𝓝 c) := by
  obtain ⟨h1,h2,h3⟩ := ideal_pair h B g hB
  have h4 := selected_error hp a ha B g hB (observed_drift hp hx)
  have h5 := selected_error hq d hd B g hB (observed_drift hq hy)
  unfold ideal at h1 h2
  unfold discrepancy at h4 h5
  exact ⟨energy_transfer h1 h4,energy_transfer h2 h5,dot_transfer h1 h2 h3 h4 h5⟩

end RelativeBlocksProof
