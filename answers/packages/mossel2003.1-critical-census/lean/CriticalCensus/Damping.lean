module

public import CriticalCensus.PhaseGap
public import CriticalCensus.Angles

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem phi_le_one {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) (t : Vec d) :
    ‖phi L s P t‖ ≤ 1 := by
  exact (P.norm_cavg (fun y => wave (angle L s P t y))).trans_eq
    (by simp only [wave_norm, FinLaw.avg_const])

theorem phi_decay {d : ℕ} {S : Set (Fin d → ℤ)} {L : Frame d} {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hl : latticeFrame S L) (hz : 0 ∈ S)
    {P : Block d} (hP : ∀ v ∈ S, ∃ y ∈ P.support, v = projected y) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, inDomain s t →
      ‖phi L s P t‖ ≤ Real.exp (-(c * ‖t‖^2)) ∧ c * ‖t‖^2 ≤ rateForm L s P t := by
  obtain ⟨K,hK,hgap⟩ := phase_gap hd hs hl hz hP
  refine ⟨(2*K)⁻¹, by positivity, ?_⟩
  intro t ht
  have half : (2*K)⁻¹ * ‖t‖^2 ≤ 1 - ‖phi L s P t‖ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    refine (hgap t ht).trans ?_
    have ha := mul_le_mul_of_nonneg_left
      (show 1 - ‖phi L s P t‖^2 ≤ 2 * (1 - ‖phi L s P t‖) from
        by nlinarith [sq_nonneg (1 - ‖phi L s P t‖)]) hK.le
    linarith
  constructor
  · exact le_trans (by linarith) (Real.add_one_le_exp _)
  · refine half.trans ?_
    have he : (phi L s P t).re = P.avg (fun y => (wave (angle L s P t y)).re) := by
      rw [phi, FinLaw.complex_eq]
      simp
    refine (sub_le_sub_left (Complex.re_le_norm _) _).trans ?_
    rw [he]
    have ha := P.avg_mono (f := fun y => 1 - (wave (angle L s P t y)).re)
      (g := fun y => (2 * Real.pi * angle L s P t y)^2 / 2)
      (fun _ _ => wave_variance _)
    rw [P.avg_sub, P.avg_const] at ha
    exact ha

end CriticalCensus
