module

public import FilteredBinary.Fiber

@[expose] public section

namespace FilteredBinary

set_option maxHeartbeats 1600000

/-- Clearing positive denominators gives an exact finite inequality description. -/
theorem chart_admissible_iff (R S T z w : ℝ) (hz : 1 < z) (hw : 1 < w) :
    Admissible (chart R S T z w) ↔
      S < z ∧ R < w ∧ R*S+T < R*z+S*w ∧
      S*T+w-R < (T+S*w-R*z)*z ∧ R*T+z-S < (T-S*w+R*z)*w := by
  have hzpos : 0 < z+1 := by linarith
  have hwpos : 0 < w+1 := by linarith
  have hzne := ne_of_gt hzpos
  have hwne := ne_of_gt hwpos
  have hA : 0 < (chart R S T z w).A ↔ S < z := by
    dsimp [chart]
    rw [div_pos_iff_of_pos_right hzpos, sub_pos]
  have hC : 0 < (chart R S T z w).C ↔ R < w := by
    dsimp [chart]
    rw [div_pos_iff_of_pos_right hwpos, sub_pos]
  have hc : (chart R S T z w).A * (chart R S T z w).C < (chart R S T z w).B ↔
      R*S+T < R*z+S*w := by
    have heq : (chart R S T z w).B - (chart R S T z w).A * (chart R S T z w).C =
        (R*z+S*w-R*S-T)/((z+1)*(w+1)) := by
      dsimp [chart]; field_simp [hzne,hwne] <;> ring
    rw [← sub_pos, heq, div_pos_iff_of_pos_right (mul_pos hzpos hwpos)]
    constructor <;> intro h <;> linarith
  have hu : (chart R S T z w).A * (chart R S T z w).B <
      (chart R S T z w).x * (chart R S T z w).C ↔
      S*T+w-R < (T+S*w-R*z)*z := by
    have heq : (chart R S T z w).x * (chart R S T z w).C -
        (chart R S T z w).A * (chart R S T z w).B =
        ((T+S*w-R*z)*z-S*T-w+R)/((z+1)^2*(w+1)) := by
      dsimp [chart]; field_simp [hzne,hwne] <;> ring
    rw [← sub_pos, heq, div_pos_iff_of_pos_right (mul_pos (sq_pos_of_pos hzpos) hwpos)]
    constructor <;> intro h <;> linarith
  have hv : (chart R S T z w).B * (chart R S T z w).C <
      (chart R S T z w).y * (chart R S T z w).A ↔
      R*T+z-S < (T-S*w+R*z)*w := by
    have heq : (chart R S T z w).y * (chart R S T z w).A -
        (chart R S T z w).B * (chart R S T z w).C =
        ((T-S*w+R*z)*w-R*T-z+S)/((z+1)*(w+1)^2) := by
      dsimp [chart]; field_simp [hzne,hwne] <;> ring
    rw [← sub_pos, heq, div_pos_iff_of_pos_right (mul_pos hzpos (sq_pos_of_pos hwpos))]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨_,_,_,_,ha,_,hc',hc'',hu',hv'⟩
    exact ⟨hA.1 ha,hC.1 hc',hc.1 hc'',hu.1 hu',hv.1 hv'⟩
  · rintro ⟨ha,hc',hc'',hu',hv'⟩
    have ha' := hA.2 ha
    have hc''' := hC.2 hc'
    have hb := lt_trans (mul_pos ha' hc''') (hc.2 hc'')
    refine ⟨?_,?_,?_,?_,ha',hb,hc''',hc.2 hc'',hu.2 hu',hv.2 hv'⟩
    · exact div_pos (sub_pos.2 hz) hzpos
    · exact (div_lt_one hzpos).2 (by linarith)
    · exact div_pos (sub_pos.2 hw) hwpos
    · exact (div_lt_one hwpos).2 (by linarith)

/-- On a fixed-data fiber all five additional inequalities are affine in z. -/
theorem fiber_admissible_iff (q : Coordinates) (hq : Admissible q) (z : ℝ)
    (hz : 1 < z) (hw : 1 < fiberY q z) :
    Admissible (fiber q z) ↔
      s q < z ∧ r q < fiberY q z ∧
      r q*s q+t q < r q*z+s q*fiberY q z ∧
      s q*t q+fiberY q z-r q < (t q+h q)*z ∧
      r q*t q+z-s q < (t q-h q)*fiberY q z := by
  have hs : s q ≠ 0 := ne_of_gt (data_positive q hq).2.2
  have hh : s q * fiberY q z - r q*z = h q := by
    dsimp [fiberY]; field_simp [hs] <;> ring
  unfold fiber
  rw [chart_admissible_iff _ _ _ _ _ hz hw]
  have hl : t q+s q*fiberY q z-r q*z = t q+h q := by linarith
  have hr : t q-s q*fiberY q z+r q*z = t q-h q := by linarith
  rw [hl,hr]

end FilteredBinary
