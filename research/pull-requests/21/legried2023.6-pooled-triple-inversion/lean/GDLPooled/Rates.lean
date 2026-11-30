module

public import GDLPooled.Algebra
public import GDLPooled.RateDefs

@[expose] public section

namespace GDLPooled

theorem branchDispersion_zero (birth death : ℝ) : branchDispersion birth death 0 = 0 := by
  simp [branchDispersion]

theorem branchDispersion_strictMono {birth death : ℝ} (hs : 0 < birth + death) :
    StrictMono (branchDispersion birth death) := by
  intro s t hst
  by_cases he : birth = death
  · simp only [branchDispersion, if_pos he]
    rw [he] at hs ⊢
    nlinarith
  · simp only [branchDispersion, if_neg he]
    rcases lt_or_gt_of_ne he with hlt | hgt
    · have hc : (birth + death) / (birth - death) < 0 := div_neg_of_pos_of_neg hs (sub_neg.mpr hlt)
      have hx : -(birth - death) * s < -(birth - death) * t := by nlinarith
      have hex := Real.exp_lt_exp.mpr hx
      exact mul_lt_mul_of_neg_left (by linarith) hc
    · have hc : 0 < (birth + death) / (birth - death) := div_pos hs (sub_pos.mpr hgt)
      have hx : -(birth - death) * t < -(birth - death) * s := by nlinarith
      have hex := Real.exp_lt_exp.mpr hx
      exact mul_lt_mul_of_pos_left (by linarith) hc

theorem branchDispersion_nonneg {birth death t : ℝ} (hs : 0 < birth + death) (ht : 0 ≤ t) :
    0 ≤ branchDispersion birth death t := by
  have h := (branchDispersion_strictMono hs).monotone ht
  simpa only [branchDispersion_zero] using h

theorem branchDispersion_exp_identity {birth death t : ℝ} (hs : birth + death ≠ 0)
    (he : birth ≠ death) :
    1 - (birth - death) * branchDispersion birth death t / (birth + death) =
      Real.exp (-(birth - death) * t) := by
  have hd : birth - death ≠ 0 := sub_ne_zero.mpr he
  simp only [branchDispersion, if_neg he]
  field_simp
  <;> ring

theorem recoverTime_branchDispersion {birth death t : ℝ} (hs : birth + death ≠ 0) :
    recoverTime birth death (branchDispersion birth death t) = t := by
  by_cases he : birth = death
  · have hc : 2 * birth ≠ 0 := by
      rw [← he] at hs
      convert hs using 1 <;> ring
    have hb : birth ≠ 0 := (mul_ne_zero_iff.mp hc).2
    simp only [recoverTime, branchDispersion, if_pos he]
    field_simp [hb]
  · have hd : birth - death ≠ 0 := sub_ne_zero.mpr he
    simp only [recoverTime, if_neg he]
    rw [branchDispersion_exp_identity hs he, Real.log_exp]
    field_simp
    <;> ring

theorem branchDispersion_recoverTime {birth death τ : ℝ} (hs : birth + death ≠ 0)
    (hτ : 0 < 1 - (birth - death) * τ / (birth + death)) :
    branchDispersion birth death (recoverTime birth death τ) = τ := by
  by_cases he : birth = death
  · have hc : 2 * birth ≠ 0 := by
      rw [← he] at hs
      convert hs using 1 <;> ring
    have hb : birth ≠ 0 := (mul_ne_zero_iff.mp hc).2
    simp only [recoverTime, branchDispersion, if_pos he]
    field_simp [hb]
  · have hd : birth - death ≠ 0 := sub_ne_zero.mpr he
    have hx : -(birth - death) *
        (-Real.log (1 - (birth - death) * τ / (birth + death)) / (birth - death)) =
        Real.log (1 - (birth - death) * τ / (birth + death)) := by field_simp
    simp only [recoverTime, branchDispersion, if_neg he]
    rw [hx, Real.exp_log hτ]
    field_simp
    <;> ring

theorem branchDispersion_feasible {birth death t : ℝ} (hs : birth + death ≠ 0) :
    0 < 1 - (birth - death) * branchDispersion birth death t / (birth + death) := by
  by_cases he : birth = death
  · simp [he]
  · rw [branchDispersion_exp_identity hs he]
    exact Real.exp_pos _

theorem recoverTime_nonneg {birth death τ : ℝ} (hs : 0 < birth + death)
    (hτ : 0 ≤ τ) (hf : 0 < 1 - (birth - death) * τ / (birth + death)) :
    0 ≤ recoverTime birth death τ := by
  by_contra hn
  have ht : recoverTime birth death τ < 0 := lt_of_not_ge hn
  have hm := branchDispersion_strictMono hs ht
  rw [branchDispersion_recoverTime (ne_of_gt hs) hf, branchDispersion_zero] at hm
  linarith

theorem branchDispersion_range {birth death τ : ℝ} (hs : 0 < birth + death) :
    (∃ t : ℝ, 0 ≤ t ∧ branchDispersion birth death t = τ) ↔
      0 ≤ τ ∧ 0 < 1 - (birth - death) * τ / (birth + death) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨branchDispersion_nonneg hs ht, branchDispersion_feasible (ne_of_gt hs)⟩
  · rintro ⟨ht, hf⟩
    exact ⟨recoverTime birth death τ, recoverTime_nonneg hs ht hf,
      branchDispersion_recoverTime (ne_of_gt hs) hf⟩

theorem branchDispersion_subcritical_range {birth death τ : ℝ} (hs : 0 < birth + death)
    (hr : birth ≤ death) :
    (∃ t : ℝ, 0 ≤ t ∧ branchDispersion birth death t = τ) ↔ 0 ≤ τ := by
  rw [branchDispersion_range hs]
  constructor
  · exact And.left
  · intro ht
    refine ⟨ht, ?_⟩
    have hh : (birth - death) * τ / (birth + death) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) ht) (le_of_lt hs)
    linarith

theorem branchDispersion_supercritical_range {birth death τ : ℝ} (hs : 0 < birth + death)
    (hr : death < birth) :
    (∃ t : ℝ, 0 ≤ t ∧ branchDispersion birth death t = τ) ↔
      0 ≤ τ ∧ τ < (birth + death) / (birth - death) := by
  rw [branchDispersion_range hs]
  have hd : 0 < birth - death := sub_pos.mpr hr
  rw [lt_div_iff₀ hd]
  constructor
  · rintro ⟨h0, hf⟩
    have hh : (birth - death) * τ / (birth + death) < 1 := by linarith
    have hh' := (div_lt_one hs).mp hh
    exact ⟨h0, by nlinarith⟩
  · rintro ⟨h0, hf⟩
    have hh : (birth - death) * τ / (birth + death) < 1 :=
      (div_lt_one hs).mpr (by nlinarith)
    exact ⟨h0, by linarith⟩

theorem pooled_branch_time_inverse {M1 M2 M3 birth death t : ℝ}
    (h3 : 0 < M3) (h2 : 0 < M2) (h13 : M1 < M3)
    (hs : 0 < birth + death) (ht : 0 ≤ t) :
    recoverTime birth death
      (recoverDispersion M1 M2 M3
        (tripleSignal M1 M2 M3 (branchDispersion birth death t))) = t := by
  rw [recoverDispersion_signal (ne_of_gt h2) (ne_of_lt h13)
    (ne_of_gt (tripleDenom_pos h3 (le_of_lt h2) (branchDispersion_nonneg hs ht)))]
  exact recoverTime_branchDispersion (ne_of_gt hs)

end GDLPooled
