module
public import DecodingAttribution.WindowGeneral

@[expose] public noncomputable section

namespace DecodingAttribution

theorem windowFrequency :
    ∀ A ∈ windowDraws 25, ∀ C ∈ A, C ≠ windowAnchor 25 →
      ((windowDraws 25).filter fun D => decide (C ∈ D)).length =
        if C.card = 1 then 2 else 1 := by
  exact allWindowsFrequency 25 (by decide)

theorem windowScore :
    weightedScore (windowDraws 25) (windowDecode 25) = 98 := by
  exact allWindowsScore 25 (by decide)

theorem windowAnchored :
    ∀ A ∈ windowDraws 25, ∃ T, A = windowAnchor 25 :: T ∧ windowAnchor 25 ∉ T := by
  exact allWindowsAnchored 25 (by decide)

theorem windowValid :
    ∀ A ∈ windowDecode 25 :: windowDraws 25, Valid (windowLengths 25) A := by
  exact allWindowsValid 25 (by decide)

theorem windowFeasible :
    Feasible (windowLengths 25) (windowDraws 25) (windowDecode 25) := by
  exact allWindowsFeasible 25 (by decide)

theorem windowMetrics :
    (pairs [windowAnchor 25]).card = 1 ∧
      ∀ A ∈ windowDraws 25, pairs [windowAnchor 25] ⊆ pairs A ∧
        122 ≤ (pairs A).card ∧ A.length ≤ 5 := by
  obtain ⟨hp,h⟩ := allWindowsMetrics 25 (by decide)
  refine ⟨hp,?_⟩
  intro A hA
  obtain ⟨hs,hk,_,hl⟩ := h A hA
  exact ⟨hs,by omega,hl⟩

theorem windowDecodeStats :
    (windowDraws 25).length = 24 ∧ (windowDecode 25).length = 26 ∧
      pairs (windowDecode 25) = pairs [windowAnchor 25] := by
  obtain ⟨top,h⟩ := allWindowsOptimal 25 (by decide)
  exact ⟨by simp [windowDraws],(h _ top).2⟩

theorem windowEffect :
    ∀ R ∈ windowDraws 25, 26/5 ≤ expansion (windowDecode 25) R ∧
      precision (windowDecode 25) R = 1 ∧ «recall» (windowDecode 25) R ≤ 1/122 := by
  intro R hR
  obtain ⟨_,hd,hp⟩ := windowDecodeStats
  obtain ⟨hs,hk,hl⟩ := windowMetrics.2 R hR
  have hl0 : 0 < R.length := by
    obtain ⟨T,rfl,_⟩ := windowAnchored R hR
    simp
  have hk0 : 0 < (pairs R).card := by omega
  rw [expansion, precision, «recall», hd, hp, Finset.inter_eq_left.mpr hs, windowMetrics.1]
  push_cast
  exact ⟨div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hl0) (by exact_mod_cast hl),
    div_one _, div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hk)⟩

end DecodingAttribution
