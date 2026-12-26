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
  obtain ⟨top,h⟩ := allWindowsOptimal 25 (by decide)
  refine ⟨top, ?_⟩
  intro B hB
  obtain ⟨score,hl,hp⟩ := h B hB
  refine ⟨score,hl,hp,?_⟩
  intro R hR
  obtain ⟨_,hd,h⟩ := windowDecodeStats
  change B.length = 26 at hl
  simpa only [expansion, precision, «recall», hd, h, hl, hp] using windowEffect R hR

end DecodingAttribution
