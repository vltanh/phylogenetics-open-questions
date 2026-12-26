module
public import YuleFit.GeometricIntegrals
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators Interval

lemma compact_kernel_bound (a : ℝ) (ha : 0<a) (hb : a<1) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a 1)) :
    ∃ C : ℝ, 0≤C ∧ ∀ k : ℕ, ‖∫ u in a..1,f u*(1-u)^k‖ ≤ C*(1-a)^k := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hC0 : 0≤C := (norm_nonneg (f a)).trans (hC a ⟨le_rfl,hb.le⟩)
  refine ⟨C*(1-a),mul_nonneg hC0 (sub_pos.mpr hb).le,fun k => ?_⟩
  calc ‖∫ u in a..1,f u*(1-u)^k‖ ≤ (C*(1-a)^k)*|1-a| := by
         apply intervalIntegral.norm_integral_le_of_norm_le_const
         intro u hu
         rw [Set.uIoc_of_le hb.le] at hu
         have hbase : 0≤1-u := sub_nonneg.mpr hu.2
         simp only [norm_mul,norm_pow,Real.norm_of_nonneg hbase]
         gcongr <;> first | positivity | exact hC u ⟨hu.1.le,hu.2⟩ | linarith [hu.1,hu.2]
       _ = C*(1-a)*(1-a)^k := by rw [abs_of_pos (sub_pos.mpr hb)]; ring

lemma prob_atom_lower (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    a^(θ+1)*(1-a)^k ≤ prob a θ k := by
  unfold prob
  have h : 0≤∫ u in a..1,u^θ*(1-u)^k := by
    apply intervalIntegral.integral_nonneg hb.le
    intro u hu
    exact mul_nonneg (Real.rpow_nonneg (ha.le.trans hu.1) _) (pow_nonneg (sub_nonneg.mpr hu.2) _)
  exact le_add_of_nonneg_right (mul_nonneg hθ.le h)

lemma prob_positive_core (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    0<prob a θ k :=
  (mul_pos (Real.rpow_pos_of_pos ha _) (pow_pos (sub_pos.mpr hb) k)).trans_le
    (prob_atom_lower a θ ha hb hθ k)

lemma prob_envelope (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    ∃ C : ℝ, 0≤C ∧ ∀ k : ℕ, ‖prob a θ k‖ ≤ C*(1-a)^k := by
  obtain ⟨C,hC,bound⟩ := compact_kernel_bound a ha hb (fun u => u^θ) (continuous_rpow_on a θ ha)
  refine ⟨a^(θ+1)+θ*C,by positivity,fun k => ?_⟩
  calc ‖prob a θ k‖ ≤ ‖a^(θ+1)*(1-a)^k‖+‖θ*(∫ u in a..1,u^θ*(1-u)^k)‖ := norm_add_le _ _
       _ = a^(θ+1)*(1-a)^k+θ*‖∫ u in a..1,u^θ*(1-u)^k‖ := by
         simp only [norm_mul,norm_pow,Real.norm_of_nonneg hθ.le,
           Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),Real.norm_of_nonneg (sub_pos.mpr hb).le]
       _ ≤ a^(θ+1)*(1-a)^k+θ*(C*(1-a)^k) := by gcongr; exact bound k
       _ = (a^(θ+1)+θ*C)*(1-a)^k := by ring

lemma shape_envelope (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    ∃ C : ℝ, 0≤C ∧ ∀ k : ℕ, ‖partialShape a θ k‖ ≤ C*(1-a)^k := by
  have cont : ContinuousOn (fun u : ℝ => u^θ*(1+θ*Real.log u)) (Set.Icc a 1) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have upos : 0<u := ha.trans_le hu.1
    have powers : ContinuousAt (fun z : ℝ => z^θ) u := continuousAt_id.rpow_const (Or.inl upos.ne')
    have logs : ContinuousAt Real.log u := continuousAt_id.log upos.ne'
    simpa only [Pi.mul_def,Pi.add_def] using powers.mul (continuousAt_const.add (continuousAt_const.mul logs))
  obtain ⟨C,hC,bound⟩ := compact_kernel_bound a ha hb _ cont
  refine ⟨a^(θ+1)*|Real.log a|+C,by positivity,fun k => ?_⟩
  calc ‖partialShape a θ k‖ ≤ ‖a^(θ+1)*Real.log a*(1-a)^k‖+
           ‖∫ u in a..1,u^θ*(1+θ*Real.log u)*(1-u)^k‖ := norm_add_le _ _
       _ = a^(θ+1)*|Real.log a| *(1-a)^k+
           ‖∫ u in a..1,u^θ*(1+θ*Real.log u)*(1-u)^k‖ := by
         simp only [norm_mul,norm_pow,Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
           Real.norm_of_nonneg (sub_pos.mpr hb).le,Real.norm_eq_abs]
       _ ≤ a^(θ+1)*|Real.log a| *(1-a)^k+C*(1-a)^k := by linarith [bound k]
       _ = (a^(θ+1)*|Real.log a|+C)*(1-a)^k := by ring

lemma cutoff_envelope_explicit (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    ‖partialA a θ k‖ ≤ (a^θ/(1-a)*(1+a))*(k+1:ℝ)*(1-a)^k := by
  have habs : |1-(k+1:ℝ)*a|≤(1+a)*(k+1:ℝ) := by
    calc _ ≤ |(1:ℝ)|+|(k+1:ℝ)*a| := by
           simpa only [Real.norm_eq_abs] using norm_sub_le (1:ℝ) ((k+1:ℝ)*a)
         _ = 1+(k+1:ℝ)*a := by simp only [abs_one,abs_mul,abs_of_pos ha,abs_of_nonneg (by positivity : 0≤(k+1:ℝ))]
         _ ≤ (1+a)*(k+1:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  calc ‖partialA a θ k‖ = (a^θ/(1-a))*(1-a)^k*|1-(k+1:ℝ)*a| := by
         simp only [partialA,norm_mul,norm_div,norm_pow,
           Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),Real.norm_of_nonneg (sub_pos.mpr hb).le,
           Real.norm_eq_abs]
         ring
       _ ≤ (a^θ/(1-a))*(1-a)^k*((1+a)*(k+1:ℝ)) :=
         mul_le_mul_of_nonneg_left habs (by positivity)
       _ = (a^θ/(1-a)*(1+a))*(k+1:ℝ)*(1-a)^k := by ring

lemma cutoff_envelope (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    ∃ C : ℝ, 0≤C ∧ ∀ k : ℕ, ‖partialA a θ k‖ ≤ C*(k+1:ℝ)*(1-a)^k := by
  exact ⟨a^θ/(1-a)*(1+a),by positivity,cutoff_envelope_explicit a θ ha hb⟩

end YuleFit
