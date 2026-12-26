module
public import YuleFit.GeometricIntegrals
public import YuleFit.ParameterIntegral
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval Topology
open MeasureTheory

lemma kernel_continuous (θ : ℝ) (hθ : 0<θ) (k : ℕ) :
    Continuous (fun u : ℝ => u^θ*(1-u)^k) := by
  exact (continuous_id.rpow_const (fun _ => Or.inr hθ.le)).mul
    ((continuous_const.sub continuous_id).pow k)

lemma cutoff_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    HasDerivAt (fun z => prob z θ k) (partialA a θ k) a := by
  have cont := kernel_continuous θ hθ k
  have integ := intervalIntegral.integral_hasDerivAt_left (cont.intervalIntegrable a 1)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_univ cont.continuousOn a (Set.mem_univ a))
    cont.continuousAt
  have atom := ((hasDerivAt_id a).rpow_const (p := θ+1) (Or.inl ha.ne')).mul
    (((hasDerivAt_const a (1:ℝ)).sub (hasDerivAt_id a)).pow k)
  have result : HasDerivAt (fun z => prob z θ k)
      ((θ+1)*a^θ*(1-a)^k + a^(θ+1)*((k:ℝ)*(1-a)^(k-1)*(-1)) +
        θ*(-(a^θ*(1-a)^k))) a := by
    simpa only [prob,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,id_eq,
      one_mul,zero_sub,add_sub_cancel_right] using atom.add (integ.const_mul θ)
  apply result.congr_deriv
  unfold partialA
  rw [Real.rpow_add ha,Real.rpow_one]
  cases k with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul,mul_zero,zero_add]
    field_simp
    ring
  | succ n =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    field_simp
    ring

lemma shape_integral_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun z => ∫ u in a..1,u^z*(1-u)^k)
      (∫ u in a..1,u^θ*Real.log u*(1-u)^k) θ := by
  apply parameter_integral_derivative a 1 θ hb.le
    (fun z u => u^z*(1-u)^k) (fun z u => u^z*Real.log u*(1-u)^k)
  · intro z
    exact (continuous_rpow_on a z ha).mul ((continuousOn_const.sub continuousOn_id).pow k)
  · apply continuousOn_of_forall_continuousAt
    intro q hq
    have hu : 0<q.2 := ha.trans_le hq.2.1
    have powers := continuousAt_snd.rpow continuousAt_fst (Or.inl hu.ne')
    have logs := continuousAt_snd.log hu.ne'
    simpa only [Pi.mul_def,Pi.sub_def,Pi.pow_def] using
      (powers.mul logs).mul ((continuousAt_const.sub continuousAt_snd).pow k)
  · intro u hu z _
    have upos : 0<u := ha.trans_le hu.1
    have deriv := ((hasDerivAt_id z).const_rpow upos).mul_const ((1-u)^k)
    simpa only [id_eq,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using deriv

lemma shape_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun z => prob a z k) (partialShape a θ k) θ := by
  have integ := shape_integral_gradient a θ ha hb k
  have atom := (((hasDerivAt_id θ).add_const 1).const_rpow ha).mul_const ((1-a)^k)
  have result : HasDerivAt (fun z => prob a z k)
      (Real.log a*a^(θ+1)*(1-a)^k +
        ((∫ u in a..1,u^θ*(1-u)^k)+θ*(∫ u in a..1,u^θ*Real.log u*(1-u)^k))) θ := by
    simpa only [prob,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,id_eq,
      add_zero,mul_one,one_mul] using atom.add ((hasDerivAt_id θ).mul integ)
  have baseCont : ContinuousOn (fun u : ℝ => u^θ*(1-u)^k) (Set.uIcc a 1) := by
    rw [Set.uIcc_of_le hb.le]
    exact (continuous_rpow_on a θ ha).mul ((continuousOn_const.sub continuousOn_id).pow k)
  have derivativeCont : ContinuousOn (fun u : ℝ => u^θ*Real.log u*(1-u)^k) (Set.uIcc a 1) := by
    rw [Set.uIcc_of_le hb.le]
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have upos := ha.trans_le hu.1
    have powers : ContinuousAt (fun z : ℝ => z^θ) u := continuousAt_id.rpow_const (Or.inl upos.ne')
    have logs : ContinuousAt Real.log u := continuousAt_id.log upos.ne'
    have pad : ContinuousAt (fun z : ℝ => (1-z)^k) u :=
      (continuousAt_const.sub continuousAt_id).pow k
    simpa only [Pi.mul_def,Pi.sub_def,Pi.pow_def] using (powers.mul logs).mul pad
  have sumint : (∫ u in a..1,u^θ*(1-u)^k)+θ*(∫ u in a..1,u^θ*Real.log u*(1-u)^k) =
      ∫ u in a..1,u^θ*(1+θ*Real.log u)*(1-u)^k := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add baseCont.intervalIntegrable (derivativeCont.intervalIntegrable.const_mul θ)]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  apply result.congr_deriv
  unfold partialShape
  rw [sumint]
  ring

/-- Theorem `gain`: derivatives of the original finite-age mixture, with its moving cutoff. -/
theorem score_gradient_core (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    HasDerivAt (fun z => prob z θ k) (partialA a θ k) a ∧
    HasDerivAt (fun z => prob a z k) (partialShape a θ k) θ := by
  exact ⟨cutoff_gradient a θ ha hb hθ k,shape_gradient a θ ha hb k⟩

end YuleFit
