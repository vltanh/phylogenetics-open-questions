import ClockMixture.Defs

namespace ClockMixture

lemma mix_mono {w a b c d : ℝ} (hw : 0≤w) (hw' : 0≤1-w)
    (ha : a≤c) (hb : b≤d) : mix w a b ≤ mix w c d := by
  exact add_le_add (mul_le_mul_of_nonneg_left ha hw) (mul_le_mul_of_nonneg_left hb hw')

lemma mix_strict {w a b c d : ℝ} (hw : 0 < w) (hw' : w < 1)
    (ha : a < c) (hb : b < d) : mix w a b < mix w c d := by
  exact add_lt_add (mul_lt_mul_of_pos_left ha hw)
    (mul_lt_mul_of_pos_left hb (by linarith))

lemma strict_left {w a b c d : ℝ} (hw : 0 < w) (he : b=d)
    (h : mix w c d < mix w a b) : c < a := by
  have hh : w*c < w*a := by dsimp [mix] at h; rw [he] at h; linarith
  exact lt_of_mul_lt_mul_left hh hw.le

lemma strict_right {w a b c d : ℝ} (hw : w < 1) (he : a=c)
    (h : mix w c d < mix w a b) : d < b := by
  have hh : (1-w)*d<(1-w)*b := by dsimp [mix] at h; rw [he] at h; linarith
  exact lt_of_mul_lt_mul_left hh (by linarith)

/-- The two strict mean contrasts force exactly the two resolved peak types. -/
theorem peak_support {w : ℝ} {x y : Vec} (hw : 0 < w) (hw' : w < 1)
    (hx : UVec x) (hy : UVec y)
    (h0 : mean w x y 2 < mean w x y 0) (h1 : mean w x y 2 < mean w x y 1) :
    (Peak0 x ∧ Peak1 y) ∨ (Peak1 x ∧ Peak0 y) := by
  have hwm : 0≤1-w := by linarith
  rcases hx with ⟨he,hℓ⟩ | ⟨he,hℓ⟩ | ⟨he,hℓ⟩ <;>
    rcases hy with ⟨hf,hm⟩ | ⟨hf,hm⟩ | ⟨hf,hm⟩
  · exact False.elim ((not_le_of_gt h0) (mix_mono hw.le hwm hℓ hm))
  · exact False.elim ((not_le_of_gt h0) (mix_mono hw.le hwm hℓ hf.le))
  · exact False.elim ((not_le_of_gt h1)
      (mix_mono hw.le hwm (by linarith) hf.le))
  · exact False.elim ((not_le_of_gt h0) (mix_mono hw.le hwm he.le hm))
  · exact False.elim ((not_le_of_gt h0) (mix_mono hw.le hwm he.le hf.le))
  · exact Or.inr ⟨⟨he, strict_left hw hf h1⟩,
      ⟨hf, strict_right hw' he h0⟩⟩
  · exact False.elim ((not_le_of_gt h1)
      (mix_mono hw.le hwm he.le (by linarith)))
  · exact Or.inl ⟨⟨he, strict_left hw hf h0⟩,
      ⟨hf, strict_right hw' he h1⟩⟩
  · exact False.elim ((not_le_of_gt h1) (mix_mono hw.le hwm he.le hf.le))

theorem score_factor (w : ℝ) (x y u v : Vec) :
    score (outerMix w x y u v)=
      w*((x 0-x 1)*(u 0-u 1))+(1-w)*((y 0-y 1)*(v 0-v 1)) := by
  dsimp [score,outerMix,mix]; ring

lemma wrong_score {w : ℝ} {x y u v : Vec} (hw : 0 < w) (hw' : w < 1)
    (hx : Peak0 x) (hy : Peak1 y) (hu : Peak1 u) (hv : Peak0 v) :
    score (outerMix w x y u v)<0 := by
  rw [score_factor]
  have hx' : 0 < x 0-x 1 := by rcases hx with ⟨h,h'⟩; linarith
  have hy' : y 0-y 1 < 0 := by rcases hy with ⟨h,h'⟩; linarith
  have hu' : u 0-u 1 < 0 := by rcases hu with ⟨h,h'⟩; linarith
  have hv' : 0 < v 0-v 1 := by rcases hv with ⟨h,h'⟩; linarith
  exact add_neg (mul_neg_of_pos_of_neg hw (mul_neg_of_pos_of_neg hx' hu'))
    (mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_neg_of_pos hy' hv'))

lemma wrong_score_reverse {w : ℝ} {x y u v : Vec} (hw : 0 < w) (hw' : w < 1)
    (hx : Peak1 x) (hy : Peak0 y) (hu : Peak0 u) (hv : Peak1 v) :
    score (outerMix w x y u v)<0 := by
  rw [score_factor]
  have hx' : x 0-x 1 < 0 := by rcases hx with ⟨h,h'⟩; linarith
  have hy' : 0 < y 0-y 1 := by rcases hy with ⟨h,h'⟩; linarith
  have hu' : 0 < u 0-u 1 := by rcases hu with ⟨h,h'⟩; linarith
  have hv' : v 0-v 1 < 0 := by rcases hv with ⟨h,h'⟩; linarith
  exact add_neg (mul_neg_of_pos_of_neg hw (mul_neg_of_neg_of_pos hx' hu'))
    (mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg hy' hv'))

/-- Positive four-moment score identifies the matching of rooted triples. -/
theorem matching_of_score {w : ℝ} {x y u v : Vec} (hw : 0 < w) (hw' : w < 1)
    (hx : UVec x) (hy : UVec y) (hu : UVec u) (hv : UVec v)
    (hL0 : mean w x y 2 < mean w x y 0) (hL1 : mean w x y 2 < mean w x y 1)
    (hR0 : mean w u v 2 < mean w u v 0) (hR1 : mean w u v 2 < mean w u v 1)
    (hs : 0 < score (outerMix w x y u v)) :
    (Peak0 x ∧ Peak1 y ∧ Peak0 u ∧ Peak1 v) ∨
      (Peak1 x ∧ Peak0 y ∧ Peak1 u ∧ Peak0 v) := by
  rcases peak_support hw hw' hx hy hL0 hL1 with ⟨hx0,hy1⟩ | ⟨hx1,hy0⟩ <;>
    rcases peak_support hw hw' hu hv hR0 hR1 with ⟨hu0,hv1⟩ | ⟨hu1,hv0⟩
  · exact Or.inl ⟨hx0,hy1,hu0,hv1⟩
  · have := wrong_score hw hw' hx0 hy1 hu1 hv0; linarith
  · have := wrong_score_reverse hw hw' hx1 hy0 hu0 hv1; linarith
  · exact Or.inr ⟨hx1,hy0,hu1,hv0⟩

lemma ultra_reverse {a b c : ℝ} (h : Ultra a b c) : Ultra c b a := by
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact Or.inr (Or.inr ⟨h.symm, by linarith⟩)
  · exact Or.inr (Or.inl ⟨h.symm, by linarith⟩)
  · exact Or.inl ⟨h.symm, by linarith⟩

/-- A wrong unrooted quartet combined with a strict rooted triple fixes its cross moment. -/
theorem wrong_quartet {s t a z : ℝ} (hs : 0 < s) (ha : 0 < a) (hst : s < t)
    (hu : Ultra s z a) (he : t*a=z*s) : z=t := by
  have hza : a < z := by
    have hpos := mul_pos (sub_pos.mpr hst) ha
    have h : s*a < s*z := by nlinarith
    exact lt_of_mul_lt_mul_left h hs.le
  have has : a=s := by
    rcases hu with ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
    · linarith
    · exact h.symm
    · linarith
  rw [has] at he
  exact (mul_right_cancel₀ (ne_of_gt hs) he).symm

/-- Arbitrary positive peak amplitudes give the certificate, provided the cross gaps hold. -/
theorem source_certificate (w bx ax byLeft ay bu au bv av zx zy : ℝ)
    (hw : 0 < w) (hw' : w < 1) (hax : 0 < ax) (hay : 0 < ay) (hau : 0 < au) (hav : 0 < av)
    (hzxL : zx < bx) (hzyL : zy < byLeft) (hzxR : zx < bu) (hzyR : zy < bv) :
    Certificate (mean w (pulse0 bx ax) (pulse1 byLeft ay))
      (mean w (pulse0 bu au) (pulse1 bv av))
      (outerMix w (pulse0 bx ax) (pulse1 byLeft ay) (pulse0 bu au) (pulse1 bv av))
      (mix w zx zy) := by
  have hwc : 0 < 1-w := by linarith
  have hx := mul_pos hw hax
  have hy := mul_pos hwc hay
  have hu := mul_pos hw hau
  have hv := mul_pos hwc hav
  have hs := add_pos (mul_pos hw (mul_pos hax hau)) (mul_pos hwc (mul_pos hay hav))
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp [mean,mix,pulse0,pulse1]; nlinarith
  · simp [mean,mix,pulse0,pulse1]; nlinarith
  · simp [mean,mix,pulse0,pulse1]; nlinarith
  · simp [mean,mix,pulse0,pulse1]; nlinarith
  · rw [score_factor]; simpa [pulse0,pulse1] using hs
  · exact mix_strict hw hw' hzxL hzyL
  · exact mix_strict hw hw' hzxR hzyR

/-- Eleven moment errors bounded by e preserve any certificate with the stated margins. -/
theorem perturbation_stability {e z z' : ℝ} {L R L' R' : Vec} {M M' : Mat}
    (hm : Margin e L R M z)
    (hL : ∀ i, |L' i-L i|≤e) (hR : ∀ i, |R' i-R i|≤e)
    (h00 : |M' 0 0-M 0 0|≤e) (h01 : |M' 0 1-M 0 1|≤e)
    (h10 : |M' 1 0-M 1 0|≤e) (h11 : |M' 1 1-M 1 1|≤e) (hz : |z'-z|≤e) :
    Certificate L' R' M' z' := by
  rcases hm with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  have l0 := abs_le.mp (hL 0); have l1 := abs_le.mp (hL 1); have l2 := abs_le.mp (hL 2)
  have r0 := abs_le.mp (hR 0); have r1 := abs_le.mp (hR 1); have r2 := abs_le.mp (hR 2)
  have m00 := abs_le.mp h00; have m01 := abs_le.mp h01
  have m10 := abs_le.mp h10; have m11 := abs_le.mp h11
  have zz := abs_le.mp hz
  unfold Certificate
  dsimp [score] at h4 ⊢
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

lemma square_gap {x y : ℝ} (hx : 0 < x) (hxy : x < y) : 0 < y^2-x^2 := by
  have hp : 0<(y-x)*(y+x) := mul_pos (sub_pos.mpr hxy) (by linarith)
  nlinarith

end ClockMixture
