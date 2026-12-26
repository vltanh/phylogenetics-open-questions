module
public import PairedMetricRooting.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PairedMetricRooting
open Finset Filter
open scoped Classical

theorem error_sandwich (d01 d02 d11 d12 h01 h02 h11 h12 η : ℝ)
    (h1 : |h01 - d01| ≤ η) (h2 : |h02 - d02| ≤ η)
    (h3 : |h11 - d11| ≤ η) (h4 : |h12 - d12| ≤ η) :
    ((d01 - d02) - (d11 - d12) = 0 →
      |(h01 - h02) - (h11 - h12)| ≤ 4 * η) ∧
    (|(h01 - h02) - (h11 - h12)| ≤ 4 * η →
      |(d01 - d02) - (d11 - d12)| ≤ 8 * η) := by
  simp only [abs_le] at *
  constructor <;> intro h <;> constructor <;> linarith

theorem strict_triplet_ranking (correct lower rival upper p q slack : ℝ)
    (hcorrect : lower ≤ correct) (hrival : rival ≤ upper)
    (hlower : p - (p - q - slack) / 2 < lower)
    (hupper : upper < q + slack + (p - q - slack) / 2) :
    rival < correct := by
  linarith

theorem halving_step (budget size next : ℕ) (hsize : size ≤ 2 ^ (budget + 1))
    (hnext : next ≤ (size + 1) / 2) :
    next ≤ 2 ^ budget := by
  rw [pow_succ] at hsize
  omega

private lemma log_ratio {x y e η : ℝ} (hx : 0 < x) (hy : 0 < y) (hη : 0 ≤ η)
    (lo : e / 2 ≤ y) (err : x - y ≤ (2 / 3) * η * e) :
    Real.log x - Real.log y ≤ (4 / 3) * η := by
  rw [← Real.log_div hx.ne' hy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  linarith only [err, mul_le_mul_of_nonneg_left lo hη]

set_option linter.unusedVariables false in
theorem jc_distance_error (D η observed expected : ℝ)
    (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hleft : Real.exp (-(4 / 3) * D) / 2 ≤ observed)
    (hright : Real.exp (-(4 / 3) * D) ≤ expected)
    (herr : |observed - expected| ≤ (2 / 3) * η * Real.exp (-(4 / 3) * D)) :
    |correctedDistance observed - correctedDistance expected| ≤ η := by
  have ep := Real.exp_pos (-(4 / 3) * D)
  have op := lt_of_lt_of_le (half_pos ep) hleft
  have xp := ep.trans_le hright
  have xlo := (half_le_self ep.le).trans hright
  have upper := log_ratio op xp hη xlo (abs_le.mp herr).2
  rw [abs_sub_comm] at herr
  have lower := log_ratio xp op hη hleft (abs_le.mp herr).2
  rw [correctedDistance, correctedDistance, abs_le]
  constructor <;> linarith only [upper, lower]

end PairedMetricRooting
