import Mathlib

namespace YuleRecovery
noncomputable section

/-- PGF of a positive geometric law with mean 1+r. -/
def geom (r z : ℝ) : ℝ := z / (1 + r * (1 - z))

/-- Probability that a genus with geometric excess r survives thinning. -/
def weight (r p : ℝ) : ℝ := p * (1 + r) / (1 + r * p)

def excess (s a : ℝ) : ℝ := Real.exp (s * a) - 1

/-- Finite-time Yule age averaging, including the primordial atom. -/
def ageAvg (g T : ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.exp (-g * T) * f T +
    ∫ a in (0 : ℝ)..T, g * Real.exp (-g * a) * f a

def survivors (s g T p : ℝ) : ℝ :=
  ageAvg g T (fun a => weight (excess s a) p)

def newGenus (s g t z : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..t, g * Real.exp (-g * a) * geom (excess s a) z

/-- Recovery PGF: thin, discard empty genera, grow each remaining
species, and add the expected contribution of new genera. -/
def post (s g T t p z : ℝ) : ℝ :=
  Real.exp (-g * t) *
      ageAvg g T (fun a =>
        geom (excess s a) (1 - p + p * geom (excess s t) z) -
          geom (excess s a) (1 - p)) /
      ageAvg g T (fun a => 1 - geom (excess s a) (1 - p)) +
    newGenus s g t z

private theorem den_pos (r z : ℝ) (hr : 0 ≤ r) (hz : z ≤ 1) :
    0 < 1 + r * (1 - z) := by
  have h := mul_nonneg hr (sub_nonneg.mpr hz)
  linarith

private theorem geom_le_one (r z : ℝ) (hr : 0 ≤ r) (hz : z ≤ 1) :
    geom r z ≤ 1 := by
  unfold geom
  apply (div_le_iff₀ (den_pos r z hr hz)).2
  have h := mul_nonneg hr (sub_nonneg.mpr hz)
  linarith

private theorem geom_one (r : ℝ) : geom r 1 = 1 := by
  simp [geom]

theorem geom_comp (r u z : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u) (hz : z ≤ 1) :
    geom r (geom u z) = geom (r + u + r * u) z := by
  have h1 := den_pos u z hu hz
  have h2 := den_pos r (geom u z) hr (geom_le_one u z hu hz)
  have hprod :
      (1 + r * (1 - geom u z)) * (1 + u * (1 - z)) =
        1 + (r + u + r * u) * (1 - z) := by
    unfold geom
    field_simp [ne_of_gt h1] <;> ring
  calc
    geom r (geom u z) =
        (z / (1 + u * (1 - z))) / (1 + r * (1 - geom u z)) := rfl
    _ = z / ((1 + r * (1 - geom u z)) * (1 + u * (1 - z))) := by
      field_simp [ne_of_gt h1, ne_of_gt h2] <;> ring
    _ = geom (r + u + r * u) z := by rw [hprod] <;> rfl

theorem thin_geom (r p y : ℝ) (hr : 0 ≤ r) (hp : 0 ≤ p) (hy : y ≤ 1) :
    geom r (1 - p + p * y) - geom r (1 - p) =
      weight r p * geom (r * p) y := by
  have h1 : 0 < 1 + r * p := by
    have h := mul_nonneg hr hp
    linarith
  have h2 := den_pos (r * p) y (mul_nonneg hr hp) hy
  unfold geom weight
  rw [show 1 + r * (1 - (1 - p + p * y)) = 1 + r * p * (1 - y) by ring,
      show 1 + r * (1 - (1 - p)) = 1 + r * p by ring]
  field_simp [ne_of_gt h1, ne_of_gt h2] <;> ring

theorem survival_geom (r p : ℝ) (hr : 0 ≤ r) (hp : 0 ≤ p) :
    1 - geom r (1 - p) = weight r p := by
  have h := thin_geom r p 1 hr hp le_rfl
  simpa only [mul_one, sub_add_cancel, geom_one] using h

theorem thin_grow (r u p z : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hp : 0 ≤ p) (hz : z ≤ 1) :
    geom r (1 - p + p * geom u z) - geom r (1 - p) =
      weight r p * geom (r * p + u + r * p * u) z := by
  rw [thin_geom r p (geom u z) hr hp (geom_le_one u z hu hz),
      geom_comp (r * p) u z (mul_nonneg hr hp) hu hz]

private theorem excess_nonneg (s a : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    0 ≤ excess s a := by
  unfold excess
  apply sub_nonneg.mpr
  have h := Real.exp_le_exp.mpr (mul_nonneg hs ha)
  simpa only [Real.exp_zero] using h

private theorem weight_pos (r p : ℝ) (hr : 0 ≤ r) (hp : 0 < p) :
    0 < weight r p := by
  unfold weight
  apply div_pos
  · exact mul_pos hp (by linarith)
  · have h := mul_nonneg hr hp.le
    linarith

private theorem ageAvg_congr (g T : ℝ) (hT : 0 ≤ T)
    {f k : ℝ → ℝ} (h : ∀ a ∈ Set.Icc (0 : ℝ) T, f a = k a) :
    ageAvg g T f = ageAvg g T k := by
  unfold ageAvg
  have hI : (∫ a in (0 : ℝ)..T, g * Real.exp (-g * a) * f a) =
      (∫ a in (0 : ℝ)..T, g * Real.exp (-g * a) * k a) := by
    apply intervalIntegral.integral_congr
    intro a ha
    change g * Real.exp (-g * a) * f a = g * Real.exp (-g * a) * k a
    rw [h a (by simpa only [Set.uIcc_of_le hT] using ha)]
  rw [h T ⟨hT, le_rfl⟩, hI]

theorem survivors_pos (s g T p : ℝ) (hs : 0 ≤ s) (hg : 0 ≤ g)
    (hT : 0 ≤ T) (hp : 0 < p) : 0 < survivors s g T p := by
  unfold survivors ageAvg
  have hI : 0 ≤ (∫ a in (0 : ℝ)..T,
      g * Real.exp (-g * a) * weight (excess s a) p) := by
    apply intervalIntegral.integral_nonneg hT
    intro a ha
    exact mul_nonneg (mul_nonneg hg (Real.exp_pos _).le)
      (weight_pos (excess s a) p (excess_nonneg s a hs ha.1) hp).le
  exact add_pos_of_pos_of_nonneg
    (mul_pos (Real.exp_pos _) (weight_pos (excess s T) p
      (excess_nonneg s T hs hT) hp)) hI

theorem recovery_formula (s g T t p z : ℝ)
    (hs : 0 ≤ s) (hT : 0 ≤ T) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hz : z ≤ 1) :
    post s g T t p z =
      Real.exp (-g * t) *
        ageAvg g T (fun a =>
          weight (excess s a) p *
            geom (excess s a * p + excess s t +
              excess s a * p * excess s t) z) /
        survivors s g T p + newGenus s g t z := by
  have hn :
      ageAvg g T (fun a =>
        geom (excess s a) (1 - p + p * geom (excess s t) z) -
          geom (excess s a) (1 - p)) =
      ageAvg g T (fun a =>
        weight (excess s a) p * geom (excess s a * p + excess s t +
          excess s a * p * excess s t) z) := by
    apply ageAvg_congr g T hT
    intro a ha
    exact thin_grow (excess s a) (excess s t) p z
      (excess_nonneg s a hs ha.1) (excess_nonneg s t hs ht) hp hz
  have hd : ageAvg g T (fun a => 1 - geom (excess s a) (1 - p)) =
      ageAvg g T (fun a => weight (excess s a) p) := by
    apply ageAvg_congr g T hT
    intro a ha
    exact survival_geom (excess s a) p (excess_nonneg s a hs ha.1) hp
  unfold post survivors
  rw [hn, hd]

end
end YuleRecovery
