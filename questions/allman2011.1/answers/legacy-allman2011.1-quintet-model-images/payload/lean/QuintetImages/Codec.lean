import QuintetImages.Defs

noncomputable section
namespace QuintetImages

theorem b_decode_encode (d : BData) : bDecode (bEncode d) = d := by
  cases d
  apply BData.ext <;> simp [bDecode, bEncode] <;> ring

theorem c_decode_encode (d : CData) : cDecode (cEncode d) = d := by
  cases d
  apply CData.ext <;> simp [cDecode, cEncode] <;> ring

theorem p_decode_encode (d : PData) : pDecode (pEncode d) = d := by
  cases d
  apply PData.ext <;> simp [pDecode, pEncode] <;> ring

theorem b_encode_mass (d : BData) : (∑ i, bEncode d i) = 1 := by
  norm_num [bEncode,Fin.sum_univ_succ] <;> ring

theorem c_encode_mass (d : CData) : (∑ i, cEncode d i) = 1 := by
  norm_num [cEncode,Fin.sum_univ_succ] <;> ring

theorem p_encode_mass (d : PData) : (∑ i, pEncode d i) = 1 := by
  norm_num [pEncode,Fin.sum_univ_succ] <;> ring

lemma b_encode_injective : Function.Injective bEncode := by
  intro d e h
  have := congrArg bDecode h
  simpa only [b_decode_encode] using this

lemma c_encode_injective : Function.Injective cEncode := by
  intro d e h
  have := congrArg cDecode h
  simpa only [c_decode_encode] using this

lemma p_encode_injective : Function.Injective pEncode := by
  intro d e h
  have := congrArg pDecode h
  simpa only [p_decode_encode] using this

lemma unit_mul {a b : ℝ} (ha : ClosedUnit a) (hb : ClosedUnit b) : ClosedUnit (a*b) := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  calc
    a*b ≤ 1*1 := mul_le_mul ha.2 hb.2 hb.1 (by norm_num)
    _ = 1 := by ring

lemma posUnit_unit {a : ℝ} (h : PosUnit a) : ClosedUnit a := ⟨h.1.le, h.2⟩
lemma openUnit_unit {a : ℝ} (h : OpenUnit a) : ClosedUnit a := ⟨h.1.le, h.2.le⟩
lemma openUnit_posUnit {a : ℝ} (h : OpenUnit a) : PosUnit a := ⟨h.1, h.2.le⟩

lemma unit_sq {a : ℝ} (h : ClosedUnit a) : a^2 ≤ 1 := by
  nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]

lemma scaled_interval {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    ∃ w : ℝ, ClosedUnit w ∧ a*w = b := by
  by_cases hz : a = 0
  · have hbz : b = 0 := by linarith
    exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp [hz, hbz]⟩
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    refine ⟨b/a, ⟨div_nonneg hb ha, (div_le_one hap).mpr hba⟩, ?_⟩
    field_simp [hz] <;> ring

end QuintetImages
