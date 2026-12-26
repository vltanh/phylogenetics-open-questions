import BootstrapCalibration.Defs

namespace BootstrapCalibration
noncomputable section

theorem log_tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log u ≤ Real.log v + (u-v)/v := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div (ne_of_gt hu) (ne_of_gt hv)] at h
  have heq : u/v-1 = (u-v)/v := by field_simp; ring
  rw [heq] at h
  linarith

theorem logObjective_tangent {a b c k z w : ℝ}
    (hc : 0 ≤ c) (hk : 0 ≤ k)
    (haz : 0 < a-z) (haw : 0 < a-w)
    (hbz : 0 < b+z) (hbw : 0 < b+w) :
    logObjective a b c k z ≤ logObjective a b c k w +
      (z-w) * (k/(b+w)-c/(a-w)) := by
  have h1 := mul_le_mul_of_nonneg_left (log_tangent haz haw) hc
  have h2 := mul_le_mul_of_nonneg_left (log_tangent hbz hbw) hk
  unfold logObjective
  have heq : c*((a-z-(a-w))/(a-w)) + k*((b+z-(b+w))/(b+w)) =
      (z-w)*(k/(b+w)-c/(a-w)) := by ring
  nlinarith

theorem score_identity {a b c k w : ℝ}
    (ha : a-w ≠ 0) (hb : b+w ≠ 0) :
    k/(b+w)-c/(a-w) = derivativeNumerator a b c k w / ((b+w)*(a-w)) := by
  unfold derivativeNumerator
  field_simp
  ring

/-- The support-line certificate is sufficient, including zero pattern counts. -/
theorem profile_certificate {a b h c k w : ℝ}
    (hh : 0 ≤ h) (ha : h < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hk : 0 ≤ k) (hw0 : 0 ≤ w) (hwh : w ≤ h)
    (hs : (w = 0 ∧ derivativeNumerator a b c k w ≤ 0) ∨
          (w = h ∧ 0 ≤ derivativeNumerator a b c k w) ∨
          derivativeNumerator a b c k w = 0) :
    ∀ z ∈ Set.Icc (0:ℝ) h, logObjective a b c k z ≤ logObjective a b c k w := by
  intro z hz
  have haz : 0 < a-z := by linarith [hz.2]
  have haw : 0 < a-w := by linarith
  have hbz : 0 < b+z := by linarith [hz.1]
  have hbw : 0 < b+w := by linarith
  have ht := logObjective_tangent hc hk haz haw hbz hbw
  rw [score_identity (ne_of_gt haw) (ne_of_gt hbw)] at ht
  have hd : 0 < (b+w)*(a-w) := mul_pos hbw haw
  have hslope : (z-w)*(derivativeNumerator a b c k w/((b+w)*(a-w))) ≤ 0 := by
    rcases hs with ⟨rfl,hs⟩ | ⟨rfl,hs⟩ | hs
    · exact mul_nonpos_of_nonneg_of_nonpos (by simpa using hz.1)
        (div_nonpos_of_nonpos_of_nonneg hs (le_of_lt hd))
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hz.2])
        (div_nonneg hs (le_of_lt hd))
    · simp [hs]
  linarith

/-- Exact solution for the internal edge for every alignment, including boundary optima. -/
theorem profile_solver {a b h c k : ℝ}
    (hh : 0 ≤ h) (ha : h < a) (hb : 0 < b) (hc : 0 ≤ c) (hk : 0 ≤ k) :
    profilePoint a b h c k ∈ Set.Icc (0:ℝ) h ∧
    ∀ z ∈ Set.Icc (0:ℝ) h,
      logObjective a b c k z ≤ logObjective a b c k (profilePoint a b h c k) := by
  unfold profilePoint
  split_ifs with h0 h1
  · constructor
    · exact ⟨le_rfl,hh⟩
    · apply profile_certificate hh ha hb hc hk le_rfl hh
      exact Or.inl ⟨rfl,by simpa [derivativeNumerator] using h0⟩
  · constructor
    · exact ⟨hh,le_rfl⟩
    · apply profile_certificate hh ha hb hc hk hh le_rfl
      apply Or.inr; apply Or.inl
      exact ⟨rfl,by dsimp [derivativeNumerator]; nlinarith⟩
  · have hD : 0 < a*k-b*c := lt_of_not_ge h0
    have hS : 0 < c+k := by
      by_contra hS
      have hc0 : c=0 := by linarith
      have hk0 : k=0 := by linarith
      simp [hc0,hk0] at hD
    have hw0 : 0 ≤ (a*k-b*c)/(c+k) := le_of_lt (div_pos hD hS)
    have hwh : (a*k-b*c)/(c+k) ≤ h := by
      apply (div_le_iff₀ hS).2
      linarith
    constructor
    · exact ⟨hw0,hwh⟩
    · apply profile_certificate hh ha hb hc hk hw0 hwh
      apply Or.inr; apply Or.inr
      dsimp [derivativeNumerator]
      field_simp
      ring

end
end BootstrapCalibration
