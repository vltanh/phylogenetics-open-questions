module
public import YuleFit.Envelopes
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators Interval

/-- A summable geometric bound uniform on a genuine neighborhood of the cutoff. -/
lemma cutoff_uniform_envelope (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    ∃ C : ℝ,0≤C ∧ ∀ x ∈ Set.Icc (a/2) ((a+1)/2),∀ k : ℕ,
      ‖partialA x θ k‖≤C*(k+1:ℝ)*(1-a/2)^k := by
  have cont : ContinuousOn (fun x : ℝ => x^θ/(1-x)*(1+x)) (Set.Icc (a/2) ((a+1)/2)) := by
    intro x hx
    have hx0 : 0<x := by linarith [hx.1]
    have hx1 : x<1 := by linarith [hx.2]
    have powers : ContinuousAt (fun z : ℝ => z^θ) x := continuousAt_id.rpow_const (Or.inl hx0.ne')
    have raw := (powers.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hx1).ne').mul
      ((continuousAt_const (y := (1:ℝ))).add continuousAt_id)
    simpa only [Pi.mul_def,Pi.div_def,Pi.sub_def,Pi.add_def,id_eq] using raw.continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have Ca := hC a ⟨by linarith,by linarith⟩
  have hC0 : 0≤C := (norm_nonneg _).trans Ca
  refine ⟨C,hC0,fun x hx k => ?_⟩
  have hx0 : 0<x := by linarith [hx.1]
  have hx1 : x<1 := by linarith [hx.2]
  have coef : x^θ/(1-x)*(1+x)≤C := (by simpa only [Real.norm_eq_abs] using (le_abs_self _).trans (hC x hx))
  calc _ ≤ (x^θ/(1-x)*(1+x))*(k+1:ℝ)*(1-x)^k := cutoff_envelope_explicit x θ hx0 hx1 k
       _ ≤ C*(k+1:ℝ)*(1-a/2)^k := by
         gcongr
         · linarith [hx.1]

/-- Uniform domination of the actual shape derivative, including its integral term. -/
lemma shape_uniform_envelope (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    ∃ C : ℝ,0≤C ∧ ∀ x ∈ Set.Icc (θ/2) (θ+1),∀ k : ℕ,
      ‖partialShape a x k‖≤C*(1-a)^k := by
  have kernel : ContinuousOn (fun q : ℝ × ℝ => q.2^q.1*(1+q.1*Real.log q.2))
      (Set.Icc (θ/2) (θ+1) ×ˢ Set.Icc a 1) := by
    intro q hq
    have upos : 0<q.2 := ha.trans_le hq.2.1
    have powers : ContinuousAt (fun q : ℝ × ℝ => q.2^q.1) q :=
      continuous_snd.continuousAt.rpow continuous_fst.continuousAt (Or.inl upos.ne')
    have logs : ContinuousAt (fun q : ℝ × ℝ => Real.log q.2) q :=
      continuous_snd.continuousAt.log upos.ne'
    simpa only [Pi.mul_def,Pi.add_def] using
      (powers.mul (continuousAt_const.add (continuous_fst.continuousAt.mul logs))).continuousWithinAt
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn kernel
  have D0 : 0≤D := (norm_nonneg _).trans (hD (θ,a) ⟨⟨by linarith,by linarith⟩,le_rfl,hb.le⟩)
  have atom : ContinuousOn (fun x : ℝ => a^(x+1)*Real.log a) (Set.Icc (θ/2) (θ+1)) := by
    fun_prop
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn atom
  have A0 : 0≤A := (norm_nonneg _).trans (hA θ ⟨by linarith,by linarith⟩)
  refine ⟨A+D*(1-a),by positivity,fun x hx k => ?_⟩
  have int : ‖∫ u in a..1,u^x*(1+x*Real.log u)*(1-u)^k‖≤(D*(1-a)^k)*|1-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [Set.uIoc_of_le hb.le] at hu
    rw [norm_mul,norm_pow,Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
    apply mul_le_mul (hD (x,u) ⟨hx,hu.1.le,hu.2⟩)
      (pow_le_pow_left₀ (sub_nonneg.mpr hu.2) (by linarith [hu.1]) k) (pow_nonneg (sub_nonneg.mpr hu.2) k) D0
  calc
    ‖partialShape a x k‖ ≤ ‖a^(x+1)*Real.log a*(1-a)^k‖+
        ‖∫ u in a..1,u^x*(1+x*Real.log u)*(1-u)^k‖ := norm_add_le _ _
    _ ≤ A*(1-a)^k+(D*(1-a)^k)*|1-a| := by
      apply add_le_add _ int
      rw [norm_mul,norm_pow,Real.norm_of_nonneg (sub_pos.mpr hb).le]
      exact mul_le_mul_of_nonneg_right (hA x hx) (pow_nonneg (sub_pos.mpr hb).le k)
    _ = (A+D*(1-a))*(1-a)^k := by rw [abs_of_pos (sub_pos.mpr hb)]; ring

end YuleFit
