import QuartetKmer.LocalOverlap

/-!
# A uniform small-fidelity ordering

A positive first derivative at zero orders the three opposite-pair sums
associated to pendant fidelities ε, 2ε, 3ε, 4ε. This is the analytic bridge
from the arbitrary-k population tangent to the finite quartet geometry.
Source-reviewed proof draft; no Lean compilation has been performed.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace QuartetKmer

/-- The opposite-pair ordering can be realized below every positive scale.
The sums of their linear coefficients are respectively 14, 11, and 10. -/
theorem exists_fidelity_below_of_deriv_pos {w : ℝ → ℝ} {d : ℝ}
    (hw : HasDerivAt w d 0) (hd : 0 < d)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < η ∧
      w (3 * ε ^ 2) + w (8 * ε ^ 2) <
        w (2 * ε ^ 2) + w (12 * ε ^ 2) ∧
      w (4 * ε ^ 2) + w (6 * ε ^ 2) <
        w (3 * ε ^ 2) + w (8 * ε ^ 2) := by
  have hscale (c : ℝ) :
      HasDerivAt (fun x : ℝ => w (c * x)) (d * c) 0 := by
    simpa only [Function.comp_def] using
      hw.comp_of_eq (0 : ℝ) (hasDerivAt_const_mul c) (by simp)
  have hab : HasDerivAt
      (fun x : ℝ => (w (2 * x) + w (12 * x)) -
        (w (3 * x) + w (8 * x))) (3 * d) 0 := by
    convert ((hscale 2).add (hscale 12)).sub
      ((hscale 3).add (hscale 8)) using 1 <;> ring
  have hbc : HasDerivAt
      (fun x : ℝ => (w (3 * x) + w (8 * x)) -
        (w (4 * x) + w (6 * x))) d 0 := by
    convert ((hscale 3).add (hscale 8)).sub
      ((hscale 4).add (hscale 6)) using 1 <;> ring
  have hab' := eventually_above_of_deriv_pos hab (by linarith : 0 < 3 * d)
  have hbc' := eventually_above_of_deriv_pos hbc hd
  have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < η ^ 2 :=
    (Iio_mem_nhds (sq_pos_of_pos hη)).filter_mono nhdsWithin_le_nhds
  have hboth : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < η ^ 2 ∧
      w (3 * x) + w (8 * x) < w (2 * x) + w (12 * x) ∧
      w (4 * x) + w (6 * x) < w (3 * x) + w (8 * x) := by
    filter_upwards [hab', hbc', hsmall, self_mem_nhdsWithin] with x ha hb hx hpos
    simp only [mul_zero, sub_self] at ha hb
    exact ⟨hpos, hx, by linarith, by linarith⟩
  obtain ⟨x, hxpos, hxsmall, hxab, hxbc⟩ := hboth.exists
  refine ⟨Real.sqrt x, Real.sqrt_pos.mpr hxpos,
    (Real.sqrt_lt (le_of_lt hxpos) (le_of_lt hη)).mpr hxsmall, ?_, ?_⟩
  · simpa only [Real.sq_sqrt (le_of_lt hxpos)] using hxab
  · simpa only [Real.sq_sqrt (le_of_lt hxpos)] using hxbc

/-- A convenient specialization that places all four pendant fidelities
ε, 2ε, 3ε, 4ε strictly between zero and one. -/
theorem exists_small_fidelity_of_deriv_pos {w : ℝ → ℝ} {d : ℝ}
    (hw : HasDerivAt w d 0) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
      w (3 * ε ^ 2) + w (8 * ε ^ 2) <
        w (2 * ε ^ 2) + w (12 * ε ^ 2) ∧
      w (4 * ε ^ 2) + w (6 * ε ^ 2) <
        w (3 * ε ^ 2) + w (8 * ε ^ 2) :=
  exists_fidelity_below_of_deriv_pos hw hd (1 / 4) (by norm_num)

end QuartetKmer
