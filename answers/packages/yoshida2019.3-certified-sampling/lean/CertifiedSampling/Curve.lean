import CertifiedSampling.Projection

namespace CertifiedSampling

variable {S : Finset ℝ} (hS : S.Nonempty)

theorem lo_le {s : ℝ} (hs : s ∈ S) : lo S hS ≤ s := Finset.inf'_le id hs
theorem le_hi {s : ℝ} (hs : s ∈ S) : s ≤ hi S hS := Finset.le_sup' id hs

theorem lo_mem : lo S hS ∈ S := by
  rcases Finset.exists_mem_eq_inf' hS id with ⟨s, hs, heq⟩
  change S.inf' hS id ∈ S
  rw [heq]
  exact hs

theorem hi_mem : hi S hS ∈ S := by
  rcases Finset.exists_mem_eq_sup' hS id with ⟨s, hs, heq⟩
  change S.sup' hS id ∈ S
  rw [heq]
  exact hs

theorem lo_le_hi : lo S hS ≤ hi S hS := le_hi hS (lo_mem hS)

theorem nearest_le (t : ℝ) {s : ℝ} (hs : s ∈ S) :
    nearest S hS t ≤ |t-s| := Finset.inf'_le _ hs

theorem nearest_nonneg (t : ℝ) : 0 ≤ nearest S hS t := by
  exact Finset.le_inf' hS _ (fun _ _ => abs_nonneg _)

theorem nearest_attained (t : ℝ) : ∃ s ∈ S, nearest S hS t = |t-s| :=
  Finset.exists_mem_eq_inf' hS _

theorem nearest_of_le_lo {t : ℝ} (h : t ≤ lo S hS) :
    nearest S hS t = lo S hS-t := by
  apply le_antisymm
  · have hh := nearest_le hS t (lo_mem hS)
    rw [abs_of_nonpos (by linarith)] at hh
    linarith
  · apply Finset.le_inf'
    intro s hs
    have hh := lo_le hS hs
    have habs := neg_le_abs (t-s)
    linarith

theorem nearest_of_hi_le {t : ℝ} (h : hi S hS ≤ t) :
    nearest S hS t = t-hi S hS := by
  apply le_antisymm
  · have hh := nearest_le hS t (hi_mem hS)
    rw [abs_of_nonneg (by linarith)] at hh
    exact hh
  · apply Finset.le_inf'
    intro s hs
    have hh := le_hi hS hs
    have habs := le_abs_self (t-s)
    linarith

theorem curve_coefficient (t s : ℝ) :
    coefficients curve (curve t) s = 2*min (t-s) 0 := by
  dsimp [coefficients, min3, curve]
  by_cases h : t ≤ s
  · have h₀ : t-s ≤ 0 := by linarith
    have h₁ : 2*t-2*s ≤ t-s := by linarith
    simp only [sub_self, min_eq_left h₀, min_eq_left h₁]
    ring
  · have h₀ : 0 ≤ t-s := by linarith
    have h₁ : 0 ≤ 2*t-2*s := by linarith
    simp only [sub_self, min_eq_right h₀, min_eq_right h₁]
    ring

theorem curve_term_zero (t s : ℝ) :
    coefficients curve (curve t) s+curve s 0 = 2*min t s := by
  rw [curve_coefficient]
  dsimp [curve]
  by_cases h : t ≤ s
  · simp only [min_eq_left h, min_eq_left (show t-s ≤ 0 by linarith)]
    ring
  · simp only [min_eq_right (le_of_not_ge h), min_eq_right (show 0 ≤ t-s by linarith)]
    ring

theorem curve_term_one (t s : ℝ) :
    coefficients curve (curve t) s+curve s 1 = t-|t-s| := by
  rw [curve_coefficient]
  dsimp [curve]
  by_cases h : t ≤ s
  · have h₀ : t-s ≤ 0 := by linarith
    simp only [min_eq_left h₀, abs_of_nonpos h₀]
    ring
  · have h₀ : 0 ≤ t-s := by linarith
    simp only [min_eq_right h₀, abs_of_nonneg h₀]
    ring

theorem curve_term_two (t s : ℝ) :
    coefficients curve (curve t) s+curve s 2 = 2*min (t-s) 0 := by
  rw [curve_coefficient]
  simp [curve]

theorem curve_projection_zero (t : ℝ) :
    projection S hS curve (curve t) 0 = 2*min t (hi S hS) := by
  apply le_antisymm
  · apply combine_le
    intro s hs
    rw [curve_term_zero]
    have hh := min_le_min_left t (le_hi hS hs)
    linarith
  · have hh := le_combine hS curve (coefficients curve (curve t)) 0 (hi_mem hS)
    rw [curve_term_zero] at hh
    exact hh

theorem curve_projection_one (t : ℝ) :
    projection S hS curve (curve t) 1 = t-nearest S hS t := by
  apply le_antisymm
  · apply combine_le
    intro s hs
    rw [curve_term_one]
    have hh := nearest_le hS t hs
    linarith
  · rcases nearest_attained hS t with ⟨s, hs, heq⟩
    have hh := le_combine hS curve (coefficients curve (curve t)) 1 hs
    rw [curve_term_one, ← heq] at hh
    exact hh

theorem curve_projection_two (t : ℝ) :
    projection S hS curve (curve t) 2 = 2*min (t-lo S hS) 0 := by
  apply le_antisymm
  · apply combine_le
    intro s hs
    rw [curve_term_two]
    have hh := lo_le hS hs
    have hm : min (t-s) 0 ≤ min (t-lo S hS) 0 := by
      apply min_le_min_right
      linarith
    linarith
  · have hh := le_combine hS curve (coefficients curve (curve t)) 2 (lo_mem hS)
    rw [curve_term_two] at hh
    exact hh

/-- Exact nearest-hull loss, including the factor two outside the selected range. -/
theorem curve_distance (t : ℝ) :
    dist (curve t) (projection S hS curve (curve t)) = residual S hS t := by
  rw [dist, projection_min_difference, sub_zero]
  change max (2*t-projection S hS curve (curve t) 0)
    (max (t-projection S hS curve (curve t) 1)
      (0-projection S hS curve (curve t) 2)) = residual S hS t
  rw [curve_projection_zero, curve_projection_one, curve_projection_two]
  unfold residual
  have hab := lo_le_hi hS
  by_cases hleft : t ≤ lo S hS
  · rw [nearest_of_le_lo hS hleft]
    have hth : t ≤ hi S hS := hleft.trans hab
    have htl : t-lo S hS ≤ 0 := by linarith
    have hlt : 0 ≤ lo S hS-t := by linarith
    have hth' : t-hi S hS ≤ 0 := by linarith
    simp only [min_eq_left hth, min_eq_left htl, max_eq_left hlt, max_eq_right hth']
    have h₁ : t-(t-(lo S hS-t)) ≤ 0-2*(t-lo S hS) := by linarith
    have h₂ : 2*t-2*t ≤ 0-2*(t-lo S hS) := by linarith
    rw [max_eq_right h₁, max_eq_right h₂]
    ring
  · by_cases hright : hi S hS ≤ t
    · rw [nearest_of_hi_le hS hright]
      have hlt : lo S hS-t ≤ 0 := by linarith
      have htl : 0 ≤ t-lo S hS := by linarith
      have hth : 0 ≤ t-hi S hS := by linarith
      simp only [min_eq_right hright, min_eq_right htl, max_eq_right hlt, max_eq_left hth]
      have h₁ : 0-2*0 ≤ t-(t-(t-hi S hS)) := by linarith
      have h₂ : t-(t-(t-hi S hS)) ≤ 2*t-2*hi S hS := by linarith
      rw [max_eq_left h₁, max_eq_left h₂]
      ring
    · have hlt : lo S hS-t ≤ 0 := by linarith
      have htl : 0 ≤ t-lo S hS := by linarith
      have hth : t ≤ hi S hS := by linarith
      have hth' : t-hi S hS ≤ 0 := by linarith
      have hd := nearest_nonneg hS t
      simp only [min_eq_left hth, min_eq_right htl, max_eq_right hlt, max_eq_right hth']
      have h₁ : 0-2*0 ≤ t-(t-nearest S hS t) := by linarith
      have h₂ : 2*t-2*t ≤ t-(t-nearest S hS t) := by linarith
      rw [max_eq_left h₁, max_eq_right h₂]
      ring

theorem residual_nonneg (t : ℝ) : 0 ≤ residual S hS t := by
  have h₀ := nearest_nonneg hS t
  have h₁ := le_max_right (lo S hS-t) 0
  have h₂ := le_max_right (t-hi S hS) 0
  dsimp [residual]
  linarith

theorem residual_ge_nearest (t : ℝ) : nearest S hS t ≤ residual S hS t := by
  have h₁ := le_max_right (lo S hS-t) 0
  have h₂ := le_max_right (t-hi S hS) 0
  dsimp [residual]
  linarith

theorem residual_zero_iff (t : ℝ) : residual S hS t = 0 ↔ t ∈ S := by
  constructor
  · intro h
    rcases nearest_attained hS t with ⟨s, hs, heq⟩
    have hnear := residual_ge_nearest hS t
    have hnonneg := nearest_nonneg hS t
    have habs : |t-s| = 0 := by linarith
    have hts : t=s := sub_eq_zero.mp (abs_eq_zero.mp habs)
    simpa [hts] using hs
  · intro ht
    have hnear : nearest S hS t = 0 := by
      apply le_antisymm
      · simpa using nearest_le hS t ht
      · exact nearest_nonneg hS t
    have hl := lo_le hS ht
    have hh := le_hi hS ht
    simp [residual, hnear, max_eq_right (show lo S hS-t ≤ 0 by linarith),
      max_eq_right (show t-hi S hS ≤ 0 by linarith)]

theorem curve_membership (t : ℝ) : InHull S hS curve (curve t) ↔ t ∈ S := by
  constructor
  · rintro ⟨coeff, hCoeff⟩
    have hnear := projection_nearest hS curve (curve t) coeff
    rw [← hCoeff, dist_self, curve_distance] at hnear
    exact (residual_zero_iff hS t).1 (le_antisymm hnear (residual_nonneg hS t))
  · intro ht
    have hz := (residual_zero_iff hS t).2 ht
    have hd := curve_distance hS t
    have hmax : max3 (fun c => curve t c-projection S hS curve (curve t) c) = 0 := by
      rw [dist, projection_min_difference, sub_zero] at hd
      linarith
    refine ⟨coefficients curve (curve t), ?_⟩
    funext c
    have hle := projection_le hS curve (curve t) c
    have hge := le_max3 (fun j => curve t j-projection S hS curve (curve t) j) c
    rw [hmax] at hge
    change curve t c = projection S hS curve (curve t) c
    linarith

end CertifiedSampling
