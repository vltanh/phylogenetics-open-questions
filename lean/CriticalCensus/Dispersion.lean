module

public import CriticalCensus.Expect
public import CriticalCensus.Phases

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem phase_dispersion {α : Type} (P : FinLaw α) (f : α → ℂ)
    (hf : ∀ x, ‖f x‖ = 1) :
    P.avg (fun x => ‖f x - P.cavg f‖^2) = 1 - ‖P.cavg f‖^2 := by
  let m := P.cavg f
  have hre : P.avg (fun x => (f x).re) = m.re := by simp [m, P.complex_eq f]
  have him : P.avg (fun x => (f x).im) = m.im := by simp [m, P.complex_eq f]
  calc
    _ = P.avg (fun x => 1 + ‖m‖^2 - 2 * (m.re * (f x).re + m.im * (f x).im)) := by
      refine P.avg_congr fun x _ => ?_
      have hu : Complex.normSq (f x) = 1 := by rw [Complex.normSq_eq_norm_sq, hf, one_pow]
      rw [Complex.normSq_apply] at hu
      simp only [m, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      linarith only [hu]
    _ = 1 - ‖m‖^2 := by
      rw [P.avg_sub, P.avg_const, P.avg_mul, P.avg_add, P.avg_mul, P.avg_mul, hre, him,
        Complex.sq_norm, Complex.normSq_apply]
      ring

theorem two_atoms {α : Type} (P : FinLaw α) {x y : α} (hx : x ∈ P.support)
    (hy : y ∈ P.support) (f : α → ℂ) (hf : ∀ z, ‖f z‖ = 1) :
    ‖f x - f y‖^2 ≤ (2 / P.weight x + 2 / P.weight y) * (1 - ‖P.cavg f‖^2) := by
  let m := P.cavg f
  have hb (a) (ha : a ∈ P.support) :
      ‖f a - m‖^2 ≤ (1 - ‖m‖^2) / P.weight a := by
    rw [le_div_iff₀ (P.pos a ha), mul_comm]
    refine le_trans ?_ (phase_dispersion P f hf).le
    exact Finset.single_le_sum (f := fun z => P.weight z * ‖f z - m‖^2)
      (fun z hz => mul_nonneg (P.pos z hz).le (sq_nonneg _)) ha
  calc
    _ ≤ (‖f x - m‖ + ‖f y - m‖)^2 := by
      rw [norm_sub_rev (f y) m]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ _ _) 2
    _ ≤ 2 * (‖f x - m‖^2 + ‖f y - m‖^2) := add_sq_le
    _ ≤ 2 * ((1 - ‖m‖^2) / P.weight x + (1 - ‖m‖^2) / P.weight y) :=
      mul_le_mul_of_nonneg_left (add_le_add (hb x hx) (hb y hy)) zero_le_two
    _ = _ := by unfold m; ring

end CriticalCensus
