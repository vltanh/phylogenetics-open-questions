module

public import ThreeStateBlocks.Origin
public import ThreeStateBlocks.Source

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ThreeStateBlocks

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `thm:bounds` Calibrations in independent closed bands attain the entire mixture interval. -/
theorem calibrationBands (q w l u j v : K) (hq : 0 ≤ q ∧ q ≤ 1)
    (hl : l ≤ u) (hj : j ≤ v) :
    feasible q w l u j v ↔ mixture q l j ≤ w ∧ w ≤ mixture q u v := by
  have h := sub_nonneg.mpr hq.2
  constructor
  · rintro ⟨x,y,hx,hx',hy,hy',rfl⟩
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left hx hq.1) (mul_le_mul_of_nonneg_left hy h),
      add_le_add (mul_le_mul_of_nonneg_left hx' hq.1) (mul_le_mul_of_nonneg_left hy' h)⟩
  · rintro ⟨hw,hw'⟩
    rcases (hw.trans hw').eq_or_lt with he|he
    · exact ⟨l,j,le_rfl,hl,le_rfl,hj,le_antisymm hw (hw'.trans he.ge)⟩
    let t := (w-mixture q l j)/(mixture q u v-mixture q l j)
    have hn := sub_pos.mpr he
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hw) hn.le
    have ht' : t ≤ 1 := (div_le_one hn).mpr (by linarith)
    have mid (a b : K) (hab : a ≤ b) : a ≤ a+t*(b-a) ∧ a+t*(b-a) ≤ b := by
      have h1 := mul_nonneg ht (sub_nonneg.mpr hab)
      have h2 := mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hab)
      constructor <;> linarith
    have hmix : t*(mixture q u v-mixture q l j) = w-mixture q l j := div_mul_cancel₀ _ hn.ne'
    refine ⟨_,_,(mid l u hl).1,(mid l u hl).2,(mid j v hj).1,(mid j v hj).2,?_⟩
    unfold mixture at hmix ⊢
    linear_combination hmix

/-- `thm:bounds` Separated calibration bands give sharp lower and upper bounds on the fraction. -/
theorem originBounds (q w l u j v : K) (hq : 0 ≤ q ∧ q ≤ 1)
    (hl : l ≤ u) (hj : j ≤ v) (h : v < l) :
    feasible q w l u j v ↔ (w-v)/(u-v) ≤ q ∧ q ≤ (w-j)/(l-j) := by
  rw [calibrationBands _ _ _ _ _ _ hq hl hj, div_le_iff₀ (sub_pos.mpr (h.trans_le hl)),
    le_div_iff₀ (sub_pos.mpr (hj.trans_lt h))]
  unfold mixture
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- `thm:entry` The direction of posterior change at an entry is determined by the class likelihood contrast. -/
theorem posteriorContrast (q u v L H : K)
    (hq : 0 < q ∧ q < 1) (hu : v < u) (hw : 0 < mixture q u v ∧ mixture q u v < 1)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (h : 0 < L+H) :
    q < entryPosterior q u v L H ↔ H < L := by
  have hn : 0 < mixture q u v * L + (1-mixture q u v) * H := by
    have hv := sub_pos.mpr hw.2
    rcases hL.eq_or_lt with he|he
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hw.1.le hL) (mul_pos hv (by linarith))
    · exact add_pos_of_pos_of_nonneg (mul_pos hw.1 he) (mul_nonneg hv.le hH)
  have hg := mul_pos (mul_pos hq.1 (sub_pos.mpr hq.2)) (sub_pos.mpr hu)
  unfold entryPosterior
  rw [lt_div_iff₀ hn, ← sub_pos, ← sub_pos (a := L)]
  conv => rhs; rw [← mul_pos_iff_of_pos_left hg]
  unfold mixture
  ring_nf

/-- `thm:calibrated` Known calibration identifies the source and entry fraction from a fixed-length tagged law. -/
theorem sourceOrigins (s t : Source) (hs : s.valid) (ht : t.valid)
    (q r u v : ℝ) (hu : v < u) (hw : mixture q u v = s.w) (hj : mixture r u v = t.w)
    (he : (s.params.alpha ≠ 0 ∧ (∀ ys : List Bool, ys.length = 5 →
              taggedLaw s.params q u v ys = taggedLaw t.params r u v ys)) ∨
          (s.len = t.len ∧ s.len ≠ s.low ∧ s.len ≠ s.high ∧
            (∀ ys : List Bool, ys.length = 4 →
              taggedLaw s.params q u v ys = taggedLaw t.params r u v ys))) :
    s = t ∧ q = r := by
  have lift (n : ℕ) (h : ∀ ys : List Bool, ys.length = n →
      taggedLaw s.params q u v ys = taggedLaw t.params r u v ys)
      (ys : List Bool) (len : ys.length = n) : s.params.law ys = t.params.law ys := by
    rw [← tagLikelihood s.params q u v hw, ← tagLikelihood t.params r u v hj, h _ len]
  have e : s = t := by
    rcases he with ⟨ha,h⟩|⟨hl,hp,hq,h⟩
    · exact branchFive s t hs ht ha (lift 5 h)
    · exact branchFour s t hs ht hl hp hq (lift 4 h)
  refine ⟨e,?_⟩
  rw [e] at hw
  exact ((calibratedRate _ _ _ _ hu.ne').mp hw).trans
    ((calibratedRate _ _ _ _ hu.ne').mp hj).symm

end ThreeStateBlocks
