module

public import DiscoSmallDuplication.TieDefs
import all DiscoSmallDuplication.TieDefs

public section
namespace DiscoSmallDuplication

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ambiguity_tally :
    edgeClasses separatePairs = ⟨492,192,1632,384,0⟩ ∧
    edgeClasses mergedA = ⟨36,48,96,0,0⟩ ∧
    edgeClasses mergedAB = ⟨6,0,12,0,0⟩ := by
  decide +kernel

theorem tie_coefficient (θ : ℝ) :
    ((492+192*θ)-(1632+192*(1-θ))/2)/2700 -
      2*((36+48*θ)-(96+48*(1-θ))/2)/180 = (55-156*θ)/225 := by
  ring

theorem deterministic_separation (j : ℕ) :
    1/5400 ≤ |(55-156*((j : ℝ)/288))/225| := by
  have b : 13*j < 1320 ∨ 1320 < 13*j := by omega
  rcases b with l|r
  · have h : 13*(j:ℝ) + 1 ≤ 1320 := by exact_mod_cast l
    exact le_trans (by linarith only [h]) (le_abs_self _)
  · have h : 1320 + 1 ≤ 13*(j:ℝ) := by exact_mod_cast r
    exact le_trans (by linarith only [h]) (neg_le_abs _)

end DiscoSmallDuplication
