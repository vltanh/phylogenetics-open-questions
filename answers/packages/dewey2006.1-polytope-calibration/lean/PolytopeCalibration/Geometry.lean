import PolytopeCalibration.Defs

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace PolytopeCalibration

private theorem log_path {H : Type*} {d : ℕ}
    (c : H → ℝ) (counts : H → Fin d → ℕ) (x : Fin d → ℝ) (h : H)
    (hc : 0 < c h) (hx : ∀ j, 0 < x j) :
    Real.log (pathWeight c counts x h) = Real.log (c h) + ∑ j, (counts h j : ℝ) * Real.log (x j) := by
  unfold pathWeight
  rw [Real.log_mul hc.ne' (prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hx j).ne')),
    Real.log_prod (fun j _ => pow_ne_zero _ (hx j).ne')]
  simp_rw [Real.log_pow]

/-- A lexicographic winner at every corner remains the winner throughout the positive box. -/
theorem cornerWinner {H : Type*} [LinearOrder H] {d : ℕ}
    (b : PositiveBox d) (c : H → ℝ) (counts : H → Fin d → ℕ) (h : H)
    (hPos : ∀ g, 0 < c g)
    (hCorners : ∀ x, b.corner x → Wins (pathWeight c counts x) h) :
    ∀ x, b.inside x → Wins (pathWeight c counts x) h := by
  classical
  intro x hx
  have xp (j : Fin d) : 0 < x j := (b.lowerPositive j).trans_le (hx j).1
  have up (j : Fin d) : 0 < b.upper j := (b.lowerPositive j).trans_le (b.ordered j)
  have positive (u : Fin d → ℝ) (hu : ∀ j, 0 < u j) (g : H) : 0 < pathWeight c counts u g :=
    mul_pos (hPos g) (prod_pos fun j _ => pow_pos (hu j) _)
  have worst (g : H) : ∃ z, b.corner z ∧ (∀ j, 0 < z j) ∧
      Real.log (pathWeight c counts x g) - Real.log (pathWeight c counts x h) ≤
        Real.log (pathWeight c counts z g) - Real.log (pathWeight c counts z h) := by
    let coeff := fun j => (counts g j : ℝ) - counts h j
    let z := fun j => if 0 ≤ coeff j then b.upper j else b.lower j
    have corner : b.corner z := by
      intro j
      by_cases hc : 0 ≤ coeff j <;> simp [z,hc]
    have zp (j : Fin d) : 0 < z j := by
      by_cases hc : 0 ≤ coeff j
      · simpa [z,hc] using up j
      · simpa [z,hc] using b.lowerPositive j
    refine ⟨z, corner, zp, ?_⟩
    rw [log_path c counts x g (hPos g) xp, log_path c counts x h (hPos h) xp,
      log_path c counts z g (hPos g) zp, log_path c counts z h (hPos h) zp]
    have expand (u : Fin d → ℝ) :
        (∑ j, (counts g j : ℝ) * Real.log (u j)) - (∑ j, (counts h j : ℝ) * Real.log (u j)) =
          ∑ j, coeff j * Real.log (u j) := by
      simp [coeff, sub_mul, sum_sub_distrib]
    have choose : (∑ j, coeff j * Real.log (x j)) ≤ ∑ j, coeff j * Real.log (z j) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hc : 0 ≤ coeff j
      · have order : Real.log (x j) ≤ Real.log (b.upper j) :=
          Real.strictMonoOn_log.monotoneOn (xp j) (up j) (hx j).2
        simpa [z,hc] using mul_le_mul_of_nonneg_left order hc
      · have order : Real.log (b.lower j) ≤ Real.log (x j) :=
          Real.strictMonoOn_log.monotoneOn (b.lowerPositive j) (xp j) (hx j).1
        simpa [z,hc] using mul_le_mul_of_nonpos_left order (le_of_not_ge hc)
    linarith [expand x,expand z]
  constructor
  · intro g
    obtain ⟨z,hz,zp,dominance⟩ := worst g
    have win : Real.log (pathWeight c counts z g) ≤ Real.log (pathWeight c counts z h) :=
      Real.strictMonoOn_log.monotoneOn (positive z zp g) (positive z zp h) ((hCorners z hz).1 g)
    exact (Real.log_le_log_iff (positive x xp g) (positive x xp h)).mp (by linarith)
  · intro g prior
    obtain ⟨z,hz,zp,dominance⟩ := worst g
    have win : Real.log (pathWeight c counts z g) < Real.log (pathWeight c counts z h) :=
      Real.strictMonoOn_log (positive z zp g) (positive z zp h) ((hCorners z hz).2 g prior)
    exact (Real.log_lt_log_iff (positive x xp g) (positive x xp h)).mp (by linarith)

/-- Positive event and complement bounds enclose the posterior match probability. -/
theorem posteriorInterval (aLo a aHi bLo b bHi : ℝ)
    (haNonneg : 0 ≤ aLo) (hbNonneg : 0 ≤ bLo) (hPos : 0 < aLo + bLo)
    (ha : aLo ≤ a ∧ a ≤ aHi) (hb : bLo ≤ b ∧ b ≤ bHi) :
    aLo / (aLo + bHi) ≤ a / (a + b) ∧ a / (a + b) ≤ aHi / (aHi + bLo) := by
  have ab : 0 < a + b := by linarith [ha.1,hb.1]
  have lo : 0 < aLo + bHi := by linarith [hb.1,hb.2]
  have hi : 0 < aHi + bLo := by linarith [ha.1,ha.2]
  constructor
  · apply (div_le_div_iff₀ lo ab).mpr
    nlinarith [mul_le_mul_of_nonneg_left hb.2 haNonneg,
      mul_le_mul_of_nonneg_right ha.1 (hbNonneg.trans (hb.1.trans hb.2))]
  · apply (div_le_div_iff₀ ab hi).mpr
    nlinarith [mul_le_mul_of_nonneg_right ha.2 hbNonneg,
      mul_le_mul_of_nonneg_left hb.1 (haNonneg.trans (ha.1.trans ha.2))]

end PolytopeCalibration
