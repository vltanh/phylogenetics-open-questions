import CertifiedSampling.Obstruction

namespace CertifiedSampling

variable {S : Finset ℝ} (hS : S.Nonempty)

theorem lo_insert_above {b : ℝ} (hb : hi S hS < b) :
    lo (insert b S) (Finset.insert_nonempty b S) = lo S hS := by
  have h := (lo_le_hi hS).trans (le_of_lt hb)
  change (insert b S).inf' _ id = S.inf' hS id
  rw [Finset.inf'_insert hS]
  exact min_eq_right h

theorem hi_insert_above {b : ℝ} (hb : hi S hS < b) :
    hi (insert b S) (Finset.insert_nonempty b S) = b := by
  change (insert b S).sup' _ id = b
  rw [Finset.sup'_insert hS]
  exact max_eq_left (le_of_lt hb)

theorem nearest_insert (b t : ℝ) :
    nearest (insert b S) (Finset.insert_nonempty b S) t =
      min |t-b| (nearest S hS t) := by
  exact Finset.inf'_insert hS (fun s => |t-s|)

theorem nearest_insert_left {b t : ℝ} (hb : hi S hS < b) (ht : t ≤ hi S hS) :
    nearest (insert b S) (Finset.insert_nonempty b S) t = nearest S hS t := by
  rw [nearest_insert hS]
  apply min_eq_right
  have hn := nearest_le hS t (hi_mem hS)
  have ha : |t-hi S hS| = hi S hS-t := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have hb' : |t-b| = b-t := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [ha] at hn
  rw [hb']
  linarith

/-- Adding the largest selected point changes only its right-hand interval. -/
theorem residual_insert_right {b : ℝ} (hb : hi S hS < b) (t : ℝ) :
    residual (insert b S) (Finset.insert_nonempty b S) t - 2*max (t-b) 0 =
      residual S hS t - 2*max (t-hi S hS) 0 + gap (hi S hS) b t := by
  unfold residual
  rw [lo_insert_above hS hb, hi_insert_above hS hb]
  have hlo := lo_le_hi hS
  by_cases hleft : t ≤ hi S hS
  · rw [nearest_insert_left hS hb hleft]
    have h₁ : t-hi S hS ≤ 0 := by linarith
    have h₂ : t-b ≤ 0 := by linarith
    have hg : gap (hi S hS) b t = 0 := by
      exact max_eq_left ((min_le_left _ _).trans h₁)
    rw [hg, max_eq_right h₁, max_eq_right h₂]
    ring
  · by_cases hright : b ≤ t
    · have ht : hi S hS ≤ t := by linarith
      have ha : |t-b| = t-b := abs_of_nonneg (by linarith)
      rw [nearest_insert hS, nearest_of_hi_le hS ht, ha,
        min_eq_left (show t-b ≤ t-hi S hS by linarith)]
      have h₁ : lo S hS-t ≤ 0 := by linarith
      have h₂ : 0 ≤ t-hi S hS := by linarith
      have h₃ : 0 ≤ t-b := by linarith
      have hg : gap (hi S hS) b t = 0 := by
        exact max_eq_left ((min_le_right _ _).trans (show b-t ≤ 0 by linarith))
      rw [hg, max_eq_right h₁, max_eq_left h₂, max_eq_left h₃]
      ring
    · have ht : hi S hS ≤ t := by linarith
      have ha : |t-b| = b-t := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [nearest_insert hS, nearest_of_hi_le hS ht, ha]
      have h₁ : lo S hS-t ≤ 0 := by linarith
      have h₂ : 0 ≤ t-hi S hS := by linarith
      have h₃ : t-b ≤ 0 := by linarith
      have hg : gap (hi S hS) b t = min (t-hi S hS) (b-t) := by
        exact max_eq_right (le_min h₂ (by linarith))
      rw [hg, max_eq_right h₁, max_eq_left h₂, max_eq_right h₃]
      rw [min_comm (b-t) (t-hi S hS)]
      ring

theorem prefix_insert_right (D : Finset ℝ) (w : ℝ → ℝ) {b : ℝ}
    (hb : hi S hS < b) :
    prefixLoss D (insert b S) (Finset.insert_nonempty b S) w =
      prefixLoss D S hS w + gapCost D w (hi S hS) b := by
  unfold prefixLoss
  rw [hi_insert_above hS hb]
  unfold loss rightCost gapCost
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have h := residual_insert_right hS hb t
  calc
    w t*residual (insert b S) (Finset.insert_nonempty b S) t - w t*(2*max (t-b) 0)
        = w t*(residual (insert b S) (Finset.insert_nonempty b S) t-2*max (t-b) 0) := by ring
    _ = w t*(residual S hS t-2*max (t-hi S hS) 0+gap (hi S hS) b t) := by rw [h]
    _ = (w t*residual S hS t-w t*(2*max (t-hi S hS) 0))+
        w t*gap (hi S hS) b t := by ring

theorem lo_singleton (s : ℝ) : lo {s} (Finset.singleton_nonempty s) = s := by simp [lo]
theorem hi_singleton (s : ℝ) : hi {s} (Finset.singleton_nonempty s) = s := by simp [hi]

theorem residual_singleton (s t : ℝ) :
    residual {s} (Finset.singleton_nonempty s) t =
      2*max (s-t) 0 + 2*max (t-s) 0 := by
  simp only [residual, nearest, Finset.inf'_singleton, lo_singleton, hi_singleton]
  by_cases h : s ≤ t
  · have h₁ : s-t ≤ 0 := by linarith
    have h₂ : 0 ≤ t-s := by linarith
    rw [max_eq_right h₁, max_eq_left h₂, abs_of_nonneg h₂]
    ring
  · have h₁ : 0 ≤ s-t := by linarith
    have h₂ : t-s ≤ 0 := by linarith
    rw [max_eq_left h₁, max_eq_right h₂, abs_of_nonpos h₂]
    ring

theorem prefix_singleton (D : Finset ℝ) (w : ℝ → ℝ) (s : ℝ) :
    prefixLoss D {s} (Finset.singleton_nonempty s) w = leftCost D w s := by
  unfold prefixLoss
  rw [hi_singleton]
  unfold loss rightCost leftCost
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [residual_singleton]
  ring

end CertifiedSampling
