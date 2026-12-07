module

public import DistanceBlobTests.Defs

public section

namespace DistanceBlobTests

theorem gap_cone_ball (gap x y r : ℝ) :
    (∃ t : ℝ, gap ≤ t ∧ |x - t| ≤ r ∧ |y - t| ≤ r) ↔
      cutDiscrepancy gap x y ≤ r := by
  simp only [cutDiscrepancy, max_le_iff, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  constructor
  · rintro ⟨t, hgap, hx, hy⟩
    rw [abs_le] at hx hy ⊢
    refine ⟨⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩, ?_, ?_⟩
    · rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy]
        linarith [hx.1]
      · rw [min_eq_right hyx]
        linarith [hy.1]
    · linarith [hx.1, hx.2]
  · rintro ⟨hxy, hgap, hr⟩
    rw [abs_le] at hxy
    have hxGap : gap ≤ x + r := by
      linarith [min_le_left x y]
    have hyGap : gap ≤ y + r := by
      linarith [min_le_right x y]
    let t := max gap (max (x - r) (y - r))
    have hxLower : x - r ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
    have hyLower : y - r ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
    have hxUpper : t ≤ x + r :=
      max_le hxGap (max_le (by linarith) (by linarith [hxy.1]))
    have hyUpper : t ≤ y + r :=
      max_le hyGap (max_le (by linarith [hxy.2]) (by linarith))
    exact ⟨t, le_max_left _ _, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem discrepancy_under_cut (gap x y trueGap : ℝ) (hgap : gap ≤ trueGap) :
    cutDiscrepancy gap x y ≤ max (|x - trueGap|) (|y - trueGap|) :=
  (gap_cone_ball _ _ _ _).mp ⟨trueGap, hgap, le_max_left _ _, le_max_right _ _⟩

theorem cutoff_radius_of_log_bound (k sigma err d : ℝ)
    (hk : 0 < k) (hsigma : 0 < sigma) (_herr : 0 ≤ err) (_hd : 0 < d)
    (hsmall : err < tableErrorRadius k sigma d) :
    logContrastError k sigma err < d := by
  have hm : err * k < sigma * (1 - Real.exp (-d / 4)) := by
    apply (lt_div_iff₀ hk).mp
    simpa only [tableErrorRadius, div_mul_eq_mul_div] using hsmall
  have hratio : k * err / sigma < 1 - Real.exp (-d / 4) :=
    (div_lt_iff₀ hsigma).mpr (by simpa only [mul_comm err k, mul_comm sigma (1 - Real.exp (-d / 4))] using hm)
  have harg : Real.exp (-d / 4) < 1 - k * err / sigma := by linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) harg
  rw [Real.log_exp] at hlog
  unfold logContrastError
  linarith

theorem outgroup_preserves_reversed_order (ab ac bc outgroup : ℝ)
    (heq : ac = bc) (hgreater : ac < ab) :
    ac + outgroup = bc + outgroup ∧ ac + outgroup < ab + outgroup :=
  by
  exact ⟨congrArg (· + outgroup) heq, by linarith⟩

end DistanceBlobTests
