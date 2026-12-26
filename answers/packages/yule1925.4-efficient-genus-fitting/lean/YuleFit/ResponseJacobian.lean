module
public import YuleFit.DifferentiatedSums
public import YuleFit.MomentIntegrals
public import YuleFit.ProjectionGram
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators Interval Topology
open Filter

lemma summary_growth (i : Fin 2) : LinearGrowth (fun k => summary k i) := by
  fin_cases i
  · exact growth_singleton
  · exact growth_nat_size

lemma summary_expectation (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (i : Fin 2) :
    (∑' k,summary k i*prob a θ k)=(![singleton a θ,meanSize a θ]) i := by
  fin_cases i
  · change (∑' k,(if k=0 then (1:ℝ) else 0)*prob a θ k)=singleton a θ
    rw [tsum_eq_single 0]
    · simpa only [ite_true,one_mul] using prob_singleton a θ ha hθ
    · intro k hk
      simp only [if_neg hk,zero_mul]
  · exact (sum_size_prob a θ ha hb).tsum_eq

lemma total_cutoff_sum (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    (∑' k,partialA a θ k)=0 := by
  have d := weighted_cutoff_derivative a θ ha hb hθ (fun _ => 1) (growth_const 1)
  simp only [one_mul] at d
  have dc : HasDerivAt (fun _ : ℝ => (1:ℝ)) (∑' k,partialA a θ k) a := by
    apply d.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ha hb] with x hx
    exact (sum_prob x θ hx.1 hx.2 hθ).tsum_eq.symm
  exact dc.unique (hasDerivAt_const a 1)

lemma total_shape_sum (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    (∑' k,partialShape a θ k)=0 := by
  have d := weighted_shape_derivative a θ ha hb hθ (fun _ => 1) (growth_const 1)
  simp only [one_mul] at d
  have dc : HasDerivAt (fun _ : ℝ => (1:ℝ)) (∑' k,partialShape a θ k) θ := by
    apply d.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hθ] with x hx
    exact (sum_prob a x ha hb hx).tsum_eq.symm
  exact dc.unique (hasDerivAt_const θ 1)

lemma summary_cutoff_sum (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (i : Fin 2) :
    (∑' k,summary k i*partialA a θ k)=(![a^θ,-a^θ/a^2]) i := by
  have d := weighted_cutoff_derivative a θ ha hb hθ (fun k => summary k i) (summary_growth i)
  have d' : HasDerivAt (fun x => (![singleton x θ,meanSize x θ]) i)
      (∑' k,summary k i*partialA a θ k) a := by
    apply d.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ha hb] with x hx
    exact (summary_expectation x θ hx.1 hx.2 hθ i).symm
  fin_cases i
  · exact d'.unique (singleton_cutoff_gradient a θ ha hb hθ)
  · exact d'.unique (mean_cutoff_gradient a θ ha hb)

lemma summary_shape_sum (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (i : Fin 2) :
    (∑' k,summary k i*partialShape a θ k)=
      (![∫ u in a..1,weight θ u,∫ u in a..1,u^(θ-2)*Real.log u]) i := by
  have d := weighted_shape_derivative a θ ha hb hθ (fun k => summary k i) (summary_growth i)
  have d' : HasDerivAt (fun x => (![singleton a x,meanSize a x]) i)
      (∑' k,summary k i*partialShape a θ k) θ := by
    apply d.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hθ] with x hx
    exact (summary_expectation a x ha hb hx i).symm
  fin_cases i
  · exact d'.unique (singleton_shape_gradient a θ ha hb hθ)
  · exact d'.unique (mean_shape_gradient a θ ha hb)

lemma weighted_partial_summable (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (g : ℕ → ℝ) (hg : LinearGrowth g) :
    Summable (fun k => g k*partialA a θ k) ∧ Summable (fun k => g k*partialShape a θ k) := by
  constructor
  · have h := model_product_summable a θ ha hb hθ hg (directional_score_envelope a θ 1 0 ha hb hθ)
    convert h using 1
    ext k
    simp only [dirScore,one_mul,zero_mul,add_zero]
    field_simp [(prob_positive_core a θ ha hb hθ k).ne']
  · have h := model_product_summable a θ ha hb hθ hg (directional_score_envelope a θ 0 1 ha hb hθ)
    convert h using 1
    ext k
    simp only [dirScore,one_mul,zero_mul,zero_add]
    field_simp [(prob_positive_core a θ ha hb hθ k).ne']

def originalMomentJacobian (a θ : ℝ) : Mat :=
  !![a^θ, ∫ u in a..1,weight θ u; -a^θ/a^2,∫ u in a..1,u^(θ-2)*Real.log u]

lemma response_jacobian (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) :
    response t ρ=originalMomentJacobian (cutoff t) (1/ρ)*
      Matrix.diagonal (![-Real.log 2*cutoff t,-1/ρ^2]) := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have hθ : 0<1/ρ := one_div_pos.mpr hρ
  have weighted (i j : Fin 2) :
      (∑' k,(summary k i-means t ρ i)*
        (![partialA (cutoff t) (1/ρ) k,partialShape (cutoff t) (1/ρ) k]) j)=
      (originalMomentJacobian (cutoff t) (1/ρ)) i j := by
    have hs := weighted_partial_summable _ _ ha hb hθ _ (summary_growth i)
    have hm := weighted_partial_summable _ _ ha hb hθ _ (growth_const (means t ρ i))
    fin_cases j
    · change (∑' k,(summary k i-means t ρ i)*partialA (cutoff t) (1/ρ) k)=_
      simp_rw [sub_mul]
      rw [hs.1.tsum_sub hm.1,tsum_mul_left,total_cutoff_sum _ _ ha hb hθ,mul_zero,sub_zero,
        summary_cutoff_sum _ _ ha hb hθ]
      fin_cases i <;> rfl
    · change (∑' k,(summary k i-means t ρ i)*partialShape (cutoff t) (1/ρ) k)=_
      simp_rw [sub_mul]
      rw [hs.2.tsum_sub hm.2,tsum_mul_left,total_shape_sum _ _ ha hb hθ,mul_zero,sub_zero,
        summary_shape_sum _ _ ha hb hθ]
      fin_cases i <;> rfl
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases j
  · change (∑' k,prob (cutoff t) (1/ρ) k*(summary k i-means t ρ i)*
      ((-Real.log 2*cutoff t)*partialA (cutoff t) (1/ρ) k/prob (cutoff t) (1/ρ) k))=
      originalMomentJacobian (cutoff t) (1/ρ) i 0*(-Real.log 2*cutoff t)
    have term (k : ℕ) : prob (cutoff t) (1/ρ) k*(summary k i-means t ρ i)*
        ((-Real.log 2*cutoff t)*partialA (cutoff t) (1/ρ) k/prob (cutoff t) (1/ρ) k)=
        ((summary k i-means t ρ i)*partialA (cutoff t) (1/ρ) k)*(-Real.log 2*cutoff t) := by
      have hp : prob (cutoff t) (1/ρ) k≠0 := (prob_positive_core _ _ ha hb hθ k).ne'
      generalize prob (cutoff t) (1/ρ) k=p at hp ⊢
      field_simp [hp] <;> ring
    simp_rw [term]
    rw [tsum_mul_right]
    exact congrArg (fun x => x*(-Real.log 2*cutoff t)) (weighted i 0)
  · change (∑' k,prob (cutoff t) (1/ρ) k*(summary k i-means t ρ i)*
      (-partialShape (cutoff t) (1/ρ) k/ρ^2/prob (cutoff t) (1/ρ) k))=
      originalMomentJacobian (cutoff t) (1/ρ) i 1*(-1/ρ^2)
    have term (k : ℕ) : prob (cutoff t) (1/ρ) k*(summary k i-means t ρ i)*
        (-partialShape (cutoff t) (1/ρ) k/ρ^2/prob (cutoff t) (1/ρ) k)=
        ((summary k i-means t ρ i)*partialShape (cutoff t) (1/ρ) k)*(-1/ρ^2) := by
      have hp : prob (cutoff t) (1/ρ) k≠0 := (prob_positive_core _ _ ha hb hθ k).ne'
      generalize prob (cutoff t) (1/ρ) k=p at hp ⊢
      field_simp [hp,hρ.ne'] <;> ring
    simp_rw [term]
    rw [tsum_mul_right]
    exact congrArg (fun x => x*(-1/ρ^2)) (weighted i 1)

lemma moment_jacobian_det (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    (originalMomentJacobian a θ).det=meanJac a θ := by
  have cw : ContinuousOn (weight θ) (Set.Icc a 1) := by
    intro u hu
    have hp := ha.trans_le hu.1
    have powers : ContinuousAt (fun z : ℝ => z^θ) u := continuousAt_id.rpow_const (Or.inl hp.ne')
    have logs : ContinuousAt Real.log u := continuousAt_id.log hp.ne'
    change ContinuousWithinAt (fun u => -u^θ*Real.log u) _ u
    simpa only [Pi.mul_def,Pi.neg_def] using (powers.neg.mul logs).continuousWithinAt
  have cm : ContinuousOn (fun u : ℝ => u^(θ-2)*Real.log u) (Set.Icc a 1) := by
    intro u hu
    have hp := ha.trans_le hu.1
    have powers : ContinuousAt (fun z : ℝ => z^(θ-2)) u := continuousAt_id.rpow_const (Or.inl hp.ne')
    have logs : ContinuousAt Real.log u := continuousAt_id.log hp.ne'
    simpa only [Pi.mul_def] using (powers.mul logs).continuousWithinAt
  have iw : IntervalIntegrable (weight θ) MeasureTheory.volume a 1 :=
    (by simpa only [Set.uIcc_of_le hb.le] using cw : ContinuousOn (weight θ) (Set.uIcc a 1)).intervalIntegrable
  have im : IntervalIntegrable (fun u : ℝ => u^(θ-2)*Real.log u) MeasureTheory.volume a 1 :=
    (by simpa only [Set.uIcc_of_le hb.le] using cm : ContinuousOn (fun u : ℝ => u^(θ-2)*Real.log u) (Set.uIcc a 1)).intervalIntegrable
  have int : (∫ u in a..1,weight θ u*(1/a^2-1/u^2))=
      (∫ u in a..1,weight θ u)/a^2+(∫ u in a..1,u^(θ-2)*Real.log u) := by
    calc
      _ = ∫ u in a..1,weight θ u/a^2+u^(θ-2)*Real.log u := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le hb.le] at hu
        change weight θ u*(1/a^2-1/u^2)=weight θ u/a^2+u^(θ-2)*Real.log u
        rw [Real.rpow_sub (ha.trans_le hu.1),Real.rpow_two]
        unfold weight
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (iw.div_const _) im]
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_mul_const]
  rw [meanJac,int,originalMomentJacobian,Matrix.det_fin_two_of]
  ring

end YuleFit
