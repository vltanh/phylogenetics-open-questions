import YuleRecovery.Defs

namespace YuleRecovery

private theorem denom_pos (k z : ℝ) (hk : 0 ≤ k) (hz1 : z ≤ 1) :
    0 < 1 + k * (1 - z) := by
  have h : 0 ≤ k * (1 - z) := mul_nonneg hk (sub_nonneg.mpr hz1)
  linarith

private theorem K_nonneg (k l : ℝ) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    0 ≤ K k l := by
  unfold K
  linarith [mul_nonneg hk hl]

private theorem geom_unit (k z : ℝ) (hk : 0 ≤ k) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ G k z ∧ G k z ≤ 1 := by
  have hd := denom_pos k z hk hz1
  unfold G
  constructor
  · exact div_nonneg hz hd.le
  · apply (div_le_iff₀ hd).2
    have h : 0 ≤ k * (1 - z) := mul_nonneg hk (sub_nonneg.mpr hz1)
    linarith

theorem thin (k p z : ℝ) (hk : 0 ≤ k)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    G k (1 - p + p * z) - G k (1 - p) = W k p * G (k * p) z := by
  have d0 : 0 < 1 + k * p := by
    linarith [mul_nonneg hk hp]
  have dz := denom_pos (k * p) z (mul_nonneg hk hp) hz1
  unfold G W
  rw [show 1 + k * (1 - (1 - p + p * z)) =
    1 + k * p * (1 - z) by ring,
    show 1 + k * (1 - (1 - p)) = 1 + k * p by ring]
  field_simp [ne_of_gt d0, ne_of_gt dz] <;> ring

theorem compose (k l z : ℝ) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    G k (G l z) = G (K k l) z := by
  have dl := denom_pos l z hl hz1
  have ht := denom_pos (K k l) z (K_nonneg k l hk hl) hz1
  unfold G
  have he : 1 + k * (1 - z / (1 + l * (1 - z))) =
      (1 + K k l * (1 - z)) / (1 + l * (1 - z)) := by
    unfold K
    field_simp [ne_of_gt dl] <;> ring
  rw [he]
  field_simp [ne_of_gt dl, ne_of_gt ht] <;> ring

theorem survival (k p : ℝ) (hk : 0 ≤ k) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - G k (1 - p) = W k p := by
  have h := thin k p 1 hk hp hp1 (by norm_num) (by norm_num)
  have g1 (a : ℝ) : G a 1 = 1 := by simp [G]
  have he : 1 - p + p * 1 = 1 := by ring
  rw [he, g1, g1, mul_one] at h
  exact h

theorem pulse_recover (k p l z : ℝ) (hk : 0 ≤ k) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hl : 0 ≤ l) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    G k (1 - p + p * G l z) - G k (1 - p) =
      W k p * G (K (k * p) l) z := by
  obtain ⟨h0,h1⟩ := geom_unit l z hl hz hz1
  rw [thin k p (G l z) hk hp hp1 h0 h1,
    compose (k * p) l z (mul_nonneg hk hp) hl hz hz1]

theorem mixture_recovery (E : (Odds → ℝ) → ℝ) (c J p l z : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl : 0 ≤ l) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    c * E (fun k => G k.val (1 - p + p * G l z) - G k.val (1 - p)) /
        E (fun k => 1 - G k.val (1 - p)) + J =
    c * E (fun k => W k.val p * G (K (k.val * p) l) z) /
        E (fun k => W k.val p) + J := by
  have hn : (fun k : Odds => G k.val (1 - p + p * G l z) - G k.val (1 - p)) =
      (fun k : Odds => W k.val p * G (K (k.val * p) l) z) := by
    funext k
    exact pulse_recover k.val p l z k.property hp hp1 hl hz hz1
  have hd : (fun k : Odds => 1 - G k.val (1 - p)) =
      (fun k : Odds => W k.val p) := by
    funext k
    exact survival k.val p k.property hp hp1
  rw [hn, hd]

theorem memory_bound (c u v w : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    |(c * u + (1 - c) * v) - (c * w + (1 - c) * v)| ≤ c := by
  rw [show (c * u + (1 - c) * v) - (c * w + (1 - c) * v) =
    c * (u - w) by ring, abs_mul, abs_of_nonneg hc]
  have h : |u - w| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    c * |u - w| ≤ c * 1 := mul_le_mul_of_nonneg_left h hc
    _ = c := mul_one c

end YuleRecovery
