module

public import RateThreshold.BalancedCertificate
public import RateThreshold.Separation

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RateThreshold

theorem balanced_cross_separation {u v y : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hy : 0 ≤ y) (hy' : y ≤ u*v) :
    balancedFalse (u^6) (v^6) y < balancedCrossMean (u^6) (v^6) y / 3 ∧
      balancedCrossMean (u^6) (v^6) y / 3 < balancedTrue (u^6) (v^6) y := by
  have huv : 0 < u*v := mul_pos hu hv
  have huv' : u*v < 1 := (mul_le_of_le_one_left hv.le hu'.le).trans_lt hv'
  have hys : 0 ≤ 1-y := by linarith
  have hw : 0 < (u*v)^3 := pow_pos huv 3
  have hw' : 0 ≤ 1-(u*v)^3 :=
    sub_nonneg.mpr (le_of_lt (pow_lt_one₀ huv.le huv' (by norm_num)))
  have hd : 0 ≤ (u^3-v^3)^2 := sq_nonneg _
  obtain ⟨hfalse,htrue⟩ := separation huv huv' hy hy'
  have hidP : balancedTrue (u^6) (v^6) y - balancedCrossMean (u^6) (v^6) y/3 =
      trueWeight ((u*v)^3) y - pendantWeight ((u*v)^3) y/3 +
      (u^3-v^3)^2*(14*(u*v)^3+6*(u*v)^3*(1-(u*v)^3)+
        6*((u*v)^3)^2*(1-y)+5*(u^3-v^3)^2)/32 := by
    unfold balancedTrue balancedCrossMean balancedCross trueWeight pendantWeight
    ring
  have hidF : balancedCrossMean (u^6) (v^6) y/3 - balancedFalse (u^6) (v^6) y =
      pendantWeight ((u*v)^3) y/3 - falseWeight ((u*v)^3) y +
      (u^3-v^3)^2*(4*(u*v)^3+(u^3-v^3)^2+6*((u*v)^3)^2*y)/32 := by
    unfold balancedFalse balancedCrossMean balancedCross falseWeight pendantWeight
    ring
  have hp : 0 ≤ (u^3-v^3)^2*(14*(u*v)^3+6*(u*v)^3*(1-(u*v)^3)+
      6*((u*v)^3)^2*(1-y)+5*(u^3-v^3)^2)/32 := by positivity
  have hf : 0 ≤ (u^3-v^3)^2*(4*(u*v)^3+(u^3-v^3)^2+
      6*((u*v)^3)^2*y)/32 := by positivity
  constructor <;> linarith

theorem balanced_switched_separation {u v y : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hvu : v ≤ u)
    (hy : 0 ≤ y) (hy' : y ≤ u*v) :
    balancedFalse (u^6) (v^6) y <
      (balancedSame (u^6) (v^6) y + balancedCross (v^6) (u^6) y)/6 := by
  have hv' : v < 1 := lt_of_le_of_lt hvu hu'
  have hx : 0 < u^6 := pow_pos hu 6
  have hz : 0 < v^6 := pow_pos hv 6
  have hx' : u^6 < 1 := pow_lt_one₀ hu.le hu' (by norm_num)
  have hz' : v^6 < 1 := pow_lt_one₀ hv.le hv' (by norm_num)
  have hx2 : 0 < 1-(u^6)^2 := by nlinarith
  have hz2 : 0 < 1-(v^6)^2 := by nlinarith
  have hend := balanced_switched_endpoint_gap hu' hv hvu
  let g : ℝ → ℝ := fun w =>
    (balancedSame (u^6) (v^6) w + balancedCross (v^6) (u^6) w)/6 -
      balancedFalse (u^6) (v^6) w
  have hzero : 0 < g 0 := by
    have hid : g 0 = ((u^6)^2*(1-(v^6)^2)+3*(v^6)^2*(1-(u^6)^2))/32 := by
      dsimp [g]
      unfold balancedSame balancedCross balancedFalse
      ring
    rw [hid]
    positivity
  have hfull : 0 < g (u*v) := hend
  have hid : (u*v)*g y = (u*v-y)*g 0 + y*g (u*v) := by
    dsimp [g]
    unfold balancedSame balancedCross balancedFalse
    ring
  have hgap : 0 < g y := by
    rcases lt_or_eq_of_le hy with hyp | hye
    · have h₁ : 0 ≤ (u*v-y)*g 0 :=
        mul_nonneg (sub_nonneg.mpr hy') hzero.le
      have h₂ : 0 < y*g (u*v) := mul_pos hyp hfull
      have h₃ : 0 < (u*v)*g y := by linarith
      exact pos_of_mul_pos_right h₃ (mul_pos hu hv).le
    · subst y
      exact hzero
  exact sub_pos.mp hgap

theorem balanced_ordered_separation {u v y : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hvu : v ≤ u)
    (hy : 0 ≤ y) (hy' : y ≤ u*v) :
    balancedFalse (u^6) (v^6) y < balancedMean (u^6) (v^6) y / 3 ∧
      balancedMean (u^6) (v^6) y / 3 < balancedTrue (u^6) (v^6) y := by
  have hv' : v < 1 := lt_of_le_of_lt hvu hu'
  have hx' : u^6 ≤ 1 := (pow_lt_one₀ hu.le hu' (by norm_num : 6 ≠ 0)).le
  have hzx : v^6 ≤ u^6 := pow_le_pow_left₀ hv.le hvu 6
  have hy1 : y ≤ 1 := le_trans hy' ((mul_le_of_le_one_left hv.le hu'.le).trans hv'.le)
  have hc := balanced_cross_separation hu hu' hv hv' hy hy'
  have hs := balanced_switched_separation hu hu' hv hvu hy hy'
  have hm := balanced_mean_le_cross (u^6) (v^6) y
  constructor
  · rw [balancedMean, balanced_ordered_pendant (pow_nonneg hv.le 6) hzx hx' hy1]
    unfold balancedPendant
    rcases le_total (balancedCross (u^6) (v^6) y)
      (balancedSame (u^6) (v^6) y) with h | h
    · rw [min_eq_left h]
      dsimp [balancedCrossMean] at hc
      linarith [hc.1]
    · rw [min_eq_right h]
      linarith
  · linarith [hc.2]

theorem balanced_separation {u v y : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hy : 0 ≤ y) (hy' : y ≤ u*v) :
    balancedFalse (u^6) (v^6) y < balancedMean (u^6) (v^6) y / 3 ∧
      balancedMean (u^6) (v^6) y / 3 < balancedTrue (u^6) (v^6) y := by
  rcases le_total v u with hvu | huv
  · exact balanced_ordered_separation hu hu' hv hvu hy hy'
  · have hs := balanced_ordered_separation hv hv' hu huv hy
      (by simpa only [mul_comm] using hy')
    obtain ⟨hP,hF,hD⟩ := balanced_symmetries (u^6) (v^6) y
    simpa only [← hP, ← hF, ← hD] using hs

end RateThreshold
