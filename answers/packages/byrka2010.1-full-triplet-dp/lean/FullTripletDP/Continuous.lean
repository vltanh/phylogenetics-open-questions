module

public import FullTripletDP.Limit
public import FullTripletDP.SharpDefs

@[expose] public section

namespace FullTripletDP

open Filter Topology

private theorem scaled_bound (a b c d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (k : ℝ) (hk : 0 < k) :
    homogeneous (a / k) (b / k) (c / k) (d / k) ≤
      infExcess * ((a / k + b / k + c / k + d / k)^3 - (d / k)^3) := by
  have h := variational_lower a b c d (by omega) hd
  unfold cubic at h
  push_cast at h
  have e : homogeneous (a / k) (b / k) (c / k) (d / k) =
      homogeneous a b c d / k^3 := by
    unfold homogeneous
    field_simp
  rw [e, ← add_div, ← add_div, ← add_div, div_pow, div_pow, ← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem real_bound (a b c d : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) :
    homogeneous a b c d ≤ infExcess * ((a + b + c + d)^3 - d^3) := by
  let f := fun x k : ℝ => (⌊x * k⌋₊ : ℝ) / k
  have h := fun x (hx : 0 ≤ x) => show Tendsto (f x) atTop (𝓝 x) from
    tendsto_nat_floor_mul_div_atTop hx
  have h₁ : Tendsto (fun k => homogeneous (f a k) (f b k) (f c k) (f d k))
      atTop (𝓝 (homogeneous a b c d)) := by
    have h₁ := h a ha.le
    have h₂ := h b hb
    have h₃ := h c hc
    have h₄ := h d hd.le
    unfold homogeneous
    have hu := (((h₁.add h₂).add h₃).pow 2).add ((h₁.const_mul 2).mul (h₂.add h₃))
    have hv := (h₁.pow 2).add ((h₁.const_mul 2).mul h₂)
    exact ((h₄.mul hu).add (h₃.mul hv)).const_mul 3
  have h₂ := (((((h a ha.le).add (h b hb)).add (h c hc)).add
    (h d hd.le)).pow 3).sub ((h d hd.le).pow 3)
  apply le_of_tendsto_of_tendsto h₁ (h₂.const_mul infExcess)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop 1),
    (tendsto_id.const_mul_atTop hd).eventually (eventually_ge_atTop 1)] with k hk hₐ hd'
  exact scaled_bound _ _ _ _ (Nat.floor_pos.mpr hₐ) (Nat.floor_pos.mpr hd') _ hk

private theorem quotient_rescale (r a b c d : ℝ) (hs : 0 < a + b + c)
    (h : ∀ p z t : ℝ, 0 ≤ p → p ≤ 1 →
      homogeneous p (1 - p - z) z t ≤ r * ((1 + t)^3 - t^3))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    homogeneous a b c d ≤ r * ((a + b + c + d)^3 - d^3) := by
  let s := a + b + c
  have hp : 0 < s := hs
  have hq := h (a/s) (c/s) (d/s) (div_nonneg ha hp.le)
    ((div_le_one hp).mpr (by dsimp [s]; linarith))
  have he : 1 - a / s - c / s = b / s := by
    field_simp
    unfold s
    ring
  have he' : homogeneous (a/s) (b/s) (c/s) (d/s) = homogeneous a b c d / s^3 := by
    unfold homogeneous
    field_simp
  rw [he, he', show 1 + d / s = (s + d) / s by rw [add_div, div_self hp.ne'],
    div_pow, div_pow, ← sub_div, ← mul_div_assoc] at hq
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < s^3)).mp hq

theorem normalized_upper (r : ℝ) (h : ∀ p z t : ℝ, 0 ≤ p → p ≤ 1 →
    homogeneous p (1 - p - z) z t ≤ r * ((1 + t)^3 - t^3)) :
    infExcess ≤ r := by
  apply variational.2
  change ratioBound r
  intro a b c d hs _
  unfold cubic
  push_cast
  exact quotient_rescale r _ _ _ _ (by exact_mod_cast hs) h
    (by positivity) (by positivity) (by positivity)

end FullTripletDP
