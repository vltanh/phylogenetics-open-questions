module
public import DecodingAttribution.Window
public import DecodingAttribution.Optimal

@[expose] public noncomputable section

namespace DecodingAttribution

theorem windowMaximizer :
    Maximizes (windowLengths 25) (windowDraws 25) (windowDecode 25) ∧
      ∀ B : Alignment 25, Maximizes (windowLengths 25) (windowDraws 25) B →
        weightedScore (windowDraws 25) B = 98 ∧ B.length = 26 ∧
        pairs B = pairs [windowAnchor 25] ∧
        ∀ R ∈ windowDraws 25, 26/5 ≤ expansion B R ∧
          precision B R = 1 ∧ «recall» B R ≤ 1/122 := by
  have h₁ : (windowAnchor 25).card = 2 := by decide +kernel
  have h₂ : (∑ i, windowLengths 25 i) = 27 := by decide +kernel
  obtain ⟨hn,hd,hp⟩ := windowDecodeStats
  obtain ⟨top,eq⟩ := singleton_optimum (windowLengths 25) (windowDraws 25)
    (windowAnchor 25) (windowDecode 25) windowAnchored (by decide +kernel)
    ⟨0, by decide +kernel⟩ windowFrequency windowFeasible
    (by rw [windowScore,h₁,h₂,hn])
  refine ⟨top, ?_⟩
  intro B hB
  have score := le_antisymm (top.2 B hB.1) (hB.2 _ top.1)
  obtain ⟨hl,h⟩ := eq B hB
  rw [h₁,h₂] at hl
  refine ⟨score.trans windowScore,hl,h,?_⟩
  intro R hR
  simpa only [expansion, precision, «recall», hd, hp, hl, h] using windowEffect R hR

end DecodingAttribution
