module

public import CriticalCensus.Forest

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem truncation_error {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |x - max (-R) (min x R)| ≤ x^2 / R := by
  have h : -R ≤ R := neg_le_self hR.le
  rcases le_total x (-R) with hx | hx
  · rw [min_eq_left (hx.trans h), max_eq_left hx, abs_of_nonpos (sub_nonpos.mpr hx),
      le_div_iff₀ hR]
    nlinarith [sq_nonneg (2*x + R)]
  rcases le_total R x with hx' | hx'
  · rw [min_eq_right hx', max_eq_right h, abs_of_nonneg (sub_nonneg.mpr hx'),
      le_div_iff₀ hR]
    nlinarith [sq_nonneg (2*x - R)]
  rw [min_eq_left hx', max_eq_right hx, sub_self, abs_zero]
  positivity

theorem truncated_mean {q b n : ℕ} {M : Channel q} (hM : Stochastic M)
    (i j : Fin q) (f : Counts q → ℝ) {R : ℝ} (hR : 0 < R) :
    |law b M n i f - law b M n j f| ≤ 2 * R * distance b M n i j +
      (law b M n i (fun c => (f c)^2) + law b M n j (fun c => (f c)^2)) / R := by
  let g := fun c => max (-R) (min (f c) R)
  let t := fun c => (g c + R) / (2 * R)
  have hR' : 0 < 2 * R := by positivity
  have ht : box t := by
    intro c
    have hlo : -R ≤ g c := le_max_left _ _
    have hhi : g c ≤ R := max_le (neg_le_self hR.le) (min_le_right _ _)
    exact ⟨div_nonneg (by linarith) hR'.le, (div_le_iff₀ hR').mpr (by linarith)⟩
  have he (a) : law b M n a g = 2 * R * law b M n a t - R := by
    calc
      _ = forest b M n [a] (fun ys => 2 * R * t (counts ys) - R) := by
        simp only [law, t, mul_div_cancel₀ _ hR'.ne', add_sub_cancel_right]
      _ = _ := by rw [forest_sub, forest_scale hM, forest_const hM]; rfl
  have hd : |law b M n i g - law b M n j g| ≤ 2 * R * distance b M n i j := by
    rw [he i, he j, sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos hR']
    exact mul_le_mul_of_nonneg_left (le_distance hM b n i j ht) hR'.le
  have herr (a) :
      |law b M n a f - law b M n a g| ≤ law b M n a (fun c => (f c)^2) / R := by
    unfold law
    rw [← inv_mul_eq_div, ← forest_scale hM, abs_sub_le_iff]
    constructor
    · rw [← forest_sub]
      refine forest_mono hM b n [a] fun ys _ => ?_
      rw [inv_mul_eq_div]
      exact (abs_sub_le_iff.mp (truncation_error hR (f (counts ys)))).1
    · rw [← forest_sub]
      refine forest_mono hM b n [a] fun ys _ => ?_
      rw [inv_mul_eq_div]
      exact (abs_sub_le_iff.mp (truncation_error hR (f (counts ys)))).2
  have hj := herr j
  rw [abs_sub_comm] at hj
  rw [add_div]
  refine (abs_sub_le _ (law b M n i g) _).trans ?_
  have h := abs_sub_le (law b M n i g) (law b M n j g) (law b M n j f)
  linarith only [herr i, hd, h, hj]

end CriticalCensus
