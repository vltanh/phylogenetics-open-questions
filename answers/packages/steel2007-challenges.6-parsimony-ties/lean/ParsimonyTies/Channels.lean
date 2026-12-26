module
public import ParsimonyTies.Moment
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

namespace Channel
variable (L : Channel)

theorem positive_factors : 0 < L.gap ∧ 0 < L.multiplier := by
  obtain ⟨_,t,lt,le,h,c,d,e,h₀,c₀,d₀,e₀,v,w,z⟩ := L.positive
  have rh := t.trans lt
  have comp : 0 ≤ 1 - L.ρ := sub_nonneg.mpr le
  have x : L.t * L.h * L.c < L.left := by
    unfold left
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right lt h) c).trans_le
      (le_add_of_nonneg_right (by positivity))
  have y : L.t * L.d * L.e < L.right := by
    unfold right
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right lt d) e).trans_le
      (le_add_of_nonneg_right (by positivity))
  have yp : 0 < L.right := lt_trans (by positivity) y
  refine ⟨sub_pos.mpr ?_,by unfold multiplier; positivity⟩
  rw [show (L.t*L.c*L.e)*(L.t*L.h*L.d) = (L.t*L.d*L.e)*(L.t*L.h*L.c) by ring]
  exact (mul_lt_mul_of_pos_right y (by positivity)).trans (mul_lt_mul_of_pos_left x yp)

theorem square_gain {J : Contrast n r} {T : Graph n} {p : Parameters n}
    (matchLaw : L.models J T p) (m : ℕ) :
    expectation (J.test m) T p =
      2 * L.b^3 * L.u^2 * L.v * L.w * L.z * L.gap * L.multiplier *
        moment T p J.anchor ^ m := by
  obtain ⟨a,b,c,d,e,_⟩ := matchLaw
  rw [J.identity,Contrast.minor,a,b,c,d,e]
  unfold gap
  ring

theorem gains {J : Contrast n r} {T : Graph n} {p : Parameters n}
    (fit : L.models J T p) (m : ℕ) :
    0 ≤ expectation (J.test m) T p ∧ (L.u ≠ 0 → 0 < expectation (J.test m) T p) := by
  rw [L.square_gain fit]
  obtain ⟨bp,_,_,_,_,_,_,_,_,_,_,_,v,w,z⟩ := L.positive
  obtain ⟨gap,mul⟩ := L.positive_factors
  have anc := fit.2.2.2.2.2
  exact ⟨by positivity,fun hu => by positivity⟩

end Channel
end ParsimonyTies
