module

public import RareRoute.Cherry

@[expose] public section

namespace RareRoute
open Finset Quartet

theorem noisy_separation (e b η : ℝ) (he : 0 < e) (he' : e ≤ 1/2)
    (hb : 0 ≤ b) (hs : 2*b+e/2 ≤ 1) (hc : 2*b+e/2 ≤ 16*e/3)
    (hη : 0 ≤ η) (hη' : η ≤ 1) :
    let B := (1-η)*b + η/3
    let d := (1-η)*e/2
    IsLaw (cherryLeft B d) ∧ IsLaw (cherryRight B d) ∧
    3/128 * signal e η ≤ 1-affinity (cherryLeft B d) (cherryRight B d) ∧
    1-affinity (cherryLeft B d) (cherryRight B d) ≤ 3/5 * signal e η := by
  intro B d
  have hu : 0 ≤ 1-η := by linarith
  have hn : 0 ≤ B := add_nonneg (mul_nonneg hu hb) (by positivity)
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hu he.le) (by norm_num)
  have hs' : 2*B+d ≤ 1 := by
    dsimp [B,d]
    linarith [mul_le_mul_of_nonneg_left hs hu]
  have high : 2*B+d ≤ 16/3 * (e+η) := by
    dsimp [B,d]
    nlinarith [mul_nonneg hη hb]
  have low : 5/12 * (e+η) ≤ 2*B+d := by
    dsimp [B,d]
    linarith [mul_nonneg hu hb,mul_le_mul_of_nonneg_left he' hη]
  obtain ⟨hp,hq,prod,lp,up⟩ := cherry_affinity B d hn hd hs'
  have hl : 0 ≤ 1-affinity (cherryLeft B d) (cherryRight B d) := by
    have hz : 0 ≤ hellingerSq (cherryLeft B d) (cherryRight B d) :=
      sum_nonneg (fun _ _ => sq_nonneg _)
    rw [affinity_identity _ _ hp hq] at hz
    linarith
  have hsx : signal e η * (e+η) = 4*d^2 := by
    have h : e+η ≠ 0 := by positivity
    rw [signal, div_mul_cancel₀ _ h]
    unfold d
    ring
  refine ⟨hp,hq,?_,?_⟩
  · have le := mul_le_mul_of_nonneg_left (up.trans (mul_le_mul_of_nonneg_left high
        (by norm_num : (0:ℝ) ≤ 2))) hl
    apply le_of_mul_le_mul_right _ (by positivity : 0 < e+η)
    linarith
  · have le := mul_le_mul_of_nonneg_left (low.trans lp) hl
    apply le_of_mul_le_mul_right _ (by positivity : 0 < e+η)
    linarith

theorem noisy_risk (e b η : ℝ) (he : 0 < e) (he' : e ≤ 1/2)
    (hb : 0 ≤ b) (hs : 2*b+e/2 ≤ 1) (hc : 2*b+e/2 ≤ 16*e/3)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (m : ℕ) :
    let B := (1-η)*b + η/3
    let d := (1-η)*e/2
    let R := pairRisk (cherryLeft B d) (cherryRight B d) m
    (1 - 6/5 * m * signal e η) / 4 ≤ R ∧ R ≤ (1 - 3/128 * signal e η)^m / 2 := by
  intro B d R
  obtain ⟨hp,hq,lo,hi⟩ := noisy_separation e b η he he' hb hs hc hη hη'
  have l := pair_lower (cherryLeft B d) (cherryRight B d) hp hq m
  rw [affinity_identity _ _ hp hq] at l
  have h := (iid_pair_bounds (cherryLeft B d) (cherryRight B d) hp hq m).2
  have hn : 0 ≤ affinity (cherryLeft B d) (cherryRight B d) :=
    sum_nonneg (fun _ _ => by positivity)
  change 3/128 * signal e η ≤ 1 - affinity (cherryLeft B d) (cherryRight B d) at lo
  change 1 - affinity (cherryLeft B d) (cherryRight B d) ≤ 3/5 * signal e η at hi
  unfold R
  constructor
  · linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) m)]
  · exact h.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hn (by linarith) m)
      (by norm_num))

end RareRoute
