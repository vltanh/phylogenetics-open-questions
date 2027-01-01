module

public import CriticalCensus.Characteristic
public import CriticalCensus.DualFrame
public import CriticalCensus.GaussianRate

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem inverse_normal {d b H h : ℕ} {F : Family d} {π : Vec (d+1)}
    {A V : ℕ → Channel d} {Q : Fin (d+1) → Block d} (hd : 0 < d)
    (hh : H ≤ h) (hh' : h ≤ 2*H) (hm : momentsMatch F b H π A V)
    (hQ : ∀ i, describes (Q i) F h [i]) (L : Frame d) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : Vec d,
      let w := fun t => (Real.exp (-mixedRate L (scale b h) Q π t) : ℂ) *
        wave (-dotProduct t (L z))
      Integrable w ∧ (∫ t, w t) = ((K * density (V h) z : ℝ) : ℂ) := by
  let U := dualCov L (V h)
  have hv := (hm h hh hh').1
  obtain ⟨hu,hf,hg⟩ := frame_forms L hv
  obtain ⟨hi,hpos⟩ := bell_integral hd hu
  have hp := (bell_integral hd hv).2
  refine ⟨(∫ t, bell U t) * (∫ t, bell (V h) t), mul_pos hpos hp, ?_⟩
  intro z w
  let v := (-(2 * Real.pi)) • L z
  have he : w = fun t => (bell U t : ℂ) * Complex.exp ((↑(dotProduct v t) : ℂ) * Complex.I) := by
    funext t
    simp only [w, rate_identity hh hh' hm hQ, wave, bell, U, hf, v, smul_dotProduct,
      smul_eq_mul, dotProduct_comm (L z) t]
    rw [neg_div, mul_neg,neg_mul]
  rw [he]
  constructor
  · have hI : Integrable (fun t => (bell U t : ℂ)) := hi.ofReal
    exact hI.mul_bdd (c := 1) (by fun_prop)
      (.of_forall fun t => (Complex.norm_exp_ofReal_mul_I _).le)
  · rw [gaussian_character hd hu, show form U v = _ from hg z]
    unfold density
    rw [mul_assoc, mul_div_cancel₀ _ hp.ne',Complex.ofReal_mul]
    rfl

end CriticalCensus
