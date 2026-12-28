module

public import TwoCycleChains.MimicDefs
public import TwoCycleChains.Image

@[expose] public noncomputable section
namespace TwoCycleChains
open scoped BigOperators

lemma window_pos (s : ℝ) (hs : s ∈ window) : 0 < s :=
  lt_of_lt_of_le (by norm_num) hs.1

theorem window_root : ∃ s ∈ window, mismatch s = 0 := by
  have hc : ContinuousOn mismatch window := by
    apply continuousOn_of_forall_continuousAt
    intro s hs
    have h := window_pos s hs
    unfold mismatch secondD xyProduct cubeSum secondA secondB
    fun_prop (disch := positivity)
  apply intermediate_value_Icc' (a:=(1472/1000 : ℝ)) (b:=1473/1000) (by norm_num) hc
  constructor <;> norm_num [mismatch,secondD,xyProduct,cubeSum,secondA,secondB]

theorem window_image (s : ℝ) (hs : s ∈ window) :
    HalfFeasible (secondA s) (secondB s) := by
  have hS : halfS (secondA s) = s := by unfold halfS secondA; ring
  unfold HalfFeasible halfD
  rw [hS]
  unfold secondB
  obtain ⟨hl,hu⟩ := hs
  have ht := pow_le_pow_left₀ (by norm_num) hl 3
  have he := pow_le_pow_left₀ (by linarith) hu 3
  have hf := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3472/1000)
    (show 3472/1000 ≤ s + 2 by linarith) 3
  have hg := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ s+2)
    (show s+2 ≤ 3473/1000 by linarith) 3
  have hj : 1/4 ≤ (2-s)^2 := by nlinarith
  have hj' : 1/4 ≤ s*(2-s)^2 := by nlinarith
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  linarith

theorem window_shift (s : ℝ) (hs : s ∈ window) :
    1/12000 < -(5877441/8000000)*secondShift s := by
  have h := window_pos s hs
  have hu : s < 3/2 := lt_of_le_of_lt hs.2 (by norm_num)
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (show 1/2 ≤ 2-s by linarith) 4
  have h3 : 0 < s^3 := by positivity
  unfold secondShift
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith

end TwoCycleChains
