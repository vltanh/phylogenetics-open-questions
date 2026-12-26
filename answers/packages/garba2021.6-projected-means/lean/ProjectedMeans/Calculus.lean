import ProjectedMeans.Quartets

open Set
open scoped Topology

namespace ProjectedMeans

theorem spectral_star (u v w t : ℝ) :
    spectralScore u v w t t t = starScore u v w t := by
  have h₀ : 1 + t + t + t = 1 + 3 * t := by ring
  have h₁ : 1 + t - t - t = 1 - t := by ring
  have h₂ : 1 - t + t - t = 1 - t := by ring
  have h₃ : 1 - t - t + t = 1 - t := by ring
  simp only [spectralScore, starScore, h₀, h₁, h₂, h₃]
  ring

theorem spectral_split (u v w t e : ℝ) :
    spectralScore u v w (t + e) t t = splitScore u v w t e := by
  have h₀ : 1 + (t + e) + t + t = 1 + 3 * t + e := by ring
  have h₁ : 1 + (t + e) - t - t = 1 - t + e := by ring
  have h₂ : 1 - (t + e) + t - t = 1 - t - e := by ring
  have h₃ : 1 - (t + e) - t + t = 1 - t - e := by ring
  simp only [spectralScore, splitScore, h₀, h₁, h₂, h₃]

theorem split_zero (u v w t : ℝ) : splitScore u v w t 0 = starScore u v w t := by
  simp only [splitScore, starScore, add_zero, sub_zero]
  ring

theorem hasDerivAt_star {u v w t : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) :
    HasDerivAt (starScore u v w) (starDerivative u v w t) t := by
  have hp : 1 + 3 * t ≠ 0 := ne_of_gt (by linarith)
  have hm : 1 - t ≠ 0 := ne_of_gt (by linarith)
  have h₀ : HasDerivAt (fun s : ℝ => Real.log (1 + 3 * s) - u)
      (3 / (1 + 3 * t)) t := by
    simpa using ((((hasDerivAt_id t).const_mul 3).const_add 1).log hp).sub_const u
  have h₁ : HasDerivAt (fun s : ℝ => Real.log (1 - s) - v)
      (-1 / (1 - t)) t := by
    simpa using (((hasDerivAt_id t).const_sub 1).log hm).sub_const v
  have h₂ : HasDerivAt (fun s : ℝ => Real.log (1 - s) - w)
      (-1 / (1 - t)) t := by
    simpa using (((hasDerivAt_id t).const_sub 1).log hm).sub_const w
  convert ((h₀.pow 2).add ((h₁.pow 2).const_mul 2)).add (h₂.pow 2) using 1
  · rfl
  · simp only [starDerivative]
    ring

theorem hasDerivAt_split {u v w t : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) :
    HasDerivAt (splitScore u v w t) (splitDerivative u v w t) 0 := by
  have hp : 1 + 3 * t ≠ 0 := ne_of_gt (by linarith)
  have hm : 1 - t ≠ 0 := ne_of_gt (by linarith)
  have h₀ : HasDerivAt (fun e : ℝ => Real.log (1 + 3 * t + e) - u)
      (1 / (1 + 3 * t)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (1 + 3 * t)).log
      (by simpa using hp)).sub_const u
  have h₁ : HasDerivAt (fun e : ℝ => Real.log (1 - t + e) - v)
      (1 / (1 - t)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (1 - t)).log
      (by simpa using hm)).sub_const v
  have h₂ : HasDerivAt (fun e : ℝ => Real.log (1 - t - e) - v)
      (-1 / (1 - t)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_sub (1 - t)).log
      (by simpa using hm)).sub_const v
  have h₃ : HasDerivAt (fun e : ℝ => Real.log (1 - t - e) - w)
      (-1 / (1 - t)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_sub (1 - t)).log
      (by simpa using hm)).sub_const w
  convert (((h₀.pow 2).add (h₁.pow 2)).add (h₂.pow 2)).add (h₃.pow 2) using 1
  · rfl
  · simp only [splitDerivative, add_zero, sub_zero]
    ring

/-- Elementary one-sided Fermat inequality, with its interval written explicitly. -/
theorem right_derivative_nonneg {f : ℝ → ℝ} {d δ : ℝ}
    (hd : HasDerivAt f d 0) (hδ : 0 < δ)
    (hm : ∀ e ∈ Icc (0 : ℝ) δ, f 0 ≤ f e) : 0 ≤ d := by
  have hmin : IsMinOn f (Icc (0 : ℝ) δ) 0 := hm
  have hc : δ ∈ posTangentConeAt (Icc (0 : ℝ) δ) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    simpa only [zero_add, segment_eq_Icc hδ.le] using
      (Subset.rfl : Icc (0 : ℝ) δ ⊆ Icc (0 : ℝ) δ)
  have he := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
    hd.hasFDerivAt.hasFDerivWithinAt hc
  have hp : 0 ≤ δ * d := by simpa [smul_eq_mul] using he
  exact nonneg_of_mul_nonneg_right hp hδ

theorem derivative_relation (u v w t : ℝ) :
    3 * splitDerivative u v w t - starDerivative u v w t =
      4 * (w - v) / (1 - t) := by
  simp only [splitDerivative, starDerivative]
  ring

theorem derivative_at_zero (u v w : ℝ) :
    starDerivative u v w 0 = -6 * u + 4 * v + 2 * w := by
  simp only [starDerivative, mul_zero, add_zero, sub_zero, Real.log_one, div_one]
  ring

theorem star_no_minimum {score : Quad → ℝ} {u v w t : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u)
    (ht : 0 ≤ t) (ht₁ : t < 1) : ¬ IsMinimizer score (pattern t t t) := by
  intro hm
  have hstar : ∀ s, 0 ≤ s → s < 1 →
      starScore u v w t ≤ starScore u v w s := by
    intro s hs hs₁
    have h := hm.2 (pattern s s s) (star_wald hs hs₁)
    rw [hc.spectral_eq t t t (star_wald ht ht₁),
      hc.spectral_eq s s s (star_wald hs hs₁), spectral_star, spectral_star] at h
    exact h
  by_cases ht₀ : t = 0
  · subst t
    have hd := right_derivative_nonneg (hasDerivAt_star (u := u) (v := v) (w := w)
      (le_refl (0 : ℝ)) (by norm_num)) (show (0 : ℝ) < 1 / 2 by norm_num)
      (fun e he => hstar e he.1 (by linarith [he.2]))
    rw [derivative_at_zero] at hd
    linarith
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht₀)
  have hmin : IsMinOn (starScore u v w) (Ioo (0 : ℝ) 1) t :=
    fun s hs => hstar s hs.1.le hs.2
  have hdstar : starDerivative u v w t = 0 :=
    (hmin.isLocalMin (Ioo_mem_nhds htpos ht₁)).hasDerivAt_eq_zero
      (hasDerivAt_star ht ht₁)
  let δ : ℝ := (1 - t) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsmin : ∀ e ∈ Icc (0 : ℝ) δ,
      splitScore u v w t 0 ≤ splitScore u v w t e := by
    intro e he
    have hte : t + e < 1 := by dsimp [δ] at he; linarith [he.2]
    have h := hm.2 (pattern (t + e) t t) (split_wald ht he.1 hte)
    rw [hc.spectral_eq t t t (star_wald ht ht₁),
      hc.spectral_eq (t + e) t t (split_wald ht he.1 hte),
      spectral_star, spectral_split] at h
    simpa only [split_zero] using h
  have hdsplit : 0 ≤ splitDerivative u v w t :=
    right_derivative_nonneg (hasDerivAt_split ht ht₁) hδ hsmin
  have hrel := derivative_relation u v w t
  have hneg : 4 * (w - v) / (1 - t) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [hdstar] at hrel
  linarith

end ProjectedMeans
