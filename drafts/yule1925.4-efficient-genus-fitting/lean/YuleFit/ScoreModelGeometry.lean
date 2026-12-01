module
public import YuleFit.ScoreLawMoments
public import YuleFit.TailScoreLimits
@[expose] public noncomputable section
namespace YuleFit
open Matrix

lemma tail_direction_zero_core (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (h1 : dH a θ x y=0) (h3 : dC3 a θ x y=0) : x=0 ∧ y=0 := by
  have hH : H a θ ≠ 0 := (div_pos (mul_pos hθ (sub_pos.mpr hb)) ha).ne'
  have hc : (H a θ)^3*y/θ^2=0 := by simpa [dC3,h1] using h3
  have hp := (div_eq_zero_iff.mp hc).resolve_right (pow_ne_zero _ hθ.ne')
  have hy := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hH)
  refine ⟨?_,hy⟩
  unfold dH at h1; rw [hy] at h1
  have : θ*x=0 := by field_simp [ha.ne'] at h1; linarith
  exact (mul_eq_zero.mp this).resolve_left hθ.ne'


lemma rate_linear_as_direction (t ρ : ℝ) (v : Vec) (k : ℕ) :
    rowLinear (rateScore t ρ) v k=dirScore (cutoff t) (1/ρ)
      ((-Real.log 2*cutoff t)*v 0) ((-1/ρ^2)*v 1) k := by
  change v 0*((-Real.log 2*cutoff t)*partialA (cutoff t) (1/ρ) k/prob (cutoff t) (1/ρ) k)+
    v 1*(-partialShape (cutoff t) (1/ρ) k/ρ^2/prob (cutoff t) (1/ρ) k)=
      (((-Real.log 2*cutoff t)*v 0)*partialA (cutoff t) (1/ρ) k+
        ((-1/ρ^2)*v 1)*partialShape (cutoff t) (1/ρ) k)/prob (cutoff t) (1/ρ) k
  ring

lemma information_posDef_core (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) : (information t ρ).PosDef := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have hθ : 0<1/ρ := one_div_pos.mpr hρ
  have hg := rate_score_growth t ρ ht hρ
  rw [information_gram]
  apply model_gram_posDef _ _ ha hb hθ _ hg
  intro v hv
  apply model_inner_self_positive _ _ ha hb hθ (row_linear_growth _ hg v)
  by_contra! zero
  have affine : ∀ k : ℕ,1≤k → dirScore (cutoff t) (1/ρ)
      ((-Real.log 2*cutoff t)*v 0) ((-1/ρ^2)*v 1) k=0+0*(k+1:ℝ) := by
    intro k hk
    rw [← rate_linear_as_direction,zero k]
    ring
  obtain ⟨h1,h3⟩ := affine_forces_coefficients_core _ _ _ _ 0 0 ha hb hθ affine
  obtain ⟨hx,hy⟩ := tail_direction_zero_core _ _ _ _ ha hb hθ h1 h3
  exact (rate_direction_nonzero t ρ ht hρ v hv).elim (fun h => h hx) (fun h => h hy)

lemma information_transpose (t ρ : ℝ) : (information t ρ).transpose=information t ρ :=
  (model_gram_hermitian (cutoff t) (1/ρ) (rateScore t ρ)).isSymm

end YuleFit
