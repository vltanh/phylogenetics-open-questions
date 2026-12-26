module
public import YuleFit.MomentInverse
public import YuleFit.MomentRange
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

lemma singleton_valid (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    0<singleton a θ ∧ singleton a θ<1 := by
  unfold singleton
  constructor
  · positivity
  · apply (div_lt_one (by linarith : 0<1+θ)).mpr
    linarith [Real.rpow_lt_one ha.le hb (show 0<θ+1 by linarith)]

lemma positive_means_injective (p q : ℝ × ℝ)
    (hp : 0<p.1 ∧ 0<p.2) (hq : 0<q.1 ∧ 0<q.2)
    (same : ∀ i,means p.1 p.2 i=means q.1 q.2 i) : p=q := by
  obtain ⟨ha,hb⟩ := cutoff_valid p.1 hp.1
  obtain ⟨hc,hd⟩ := cutoff_valid q.1 hq.1
  have ht := one_div_pos.mpr hp.2
  have hu := one_div_pos.mpr hq.2
  have valid := singleton_valid _ _ ha hb ht
  have second := (moment_range_core (singleton (cutoff p.1) (1/p.2))
    (meanSize (cutoff p.1) (1/p.2)) valid.1 valid.2).2
  have aIn : isMoment (singleton (cutoff p.1) (1/p.2)) (meanSize (cutoff p.1) (1/p.2))
      (cutoff p.1,1/p.2) := ⟨ha,hb,ht,rfl,rfl⟩
  have bIn : isMoment (singleton (cutoff p.1) (1/p.2)) (meanSize (cutoff p.1) (1/p.2))
      (cutoff q.1,1/q.2) := by
    refine ⟨hc,hd,hu,?_,?_⟩
    · exact (same 0).symm
    · exact (same 1).symm
  have coordinates := second aIn bIn
  have ca := congrArg Prod.fst coordinates
  have ct := congrArg Prod.snd coordinates
  have age : p.1=q.1 := by
    change (2:ℝ)^(-p.1)=2^(-q.1) at ca
    exact neg_injective ((Real.rpow_right_inj (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp ca)
  have ratio : p.2=q.2 := by
    change 1/p.2=1/q.2 at ct
    exact inv_injective (by simpa only [one_div] using ct)
  exact Prod.ext age ratio

lemma is_start_unique {n : ℕ} (w : Fin n → ℕ) (p q : ℝ × ℝ)
    (hp : isStart w p) (hq : isStart w q) : p=q := by
  exact positive_means_injective p q ⟨hp.1,hp.2.1⟩ ⟨hq.1,hq.2.1⟩
    (fun i => (hp.2.2 i).trans (hq.2.2 i).symm)

lemma start_eq_of_is_start {n : ℕ} (w : Fin n → ℕ) (p : ℝ × ℝ) (hp : isStart w p) : start w=p := by
  have hexists : ∃ q,isStart w q := ⟨p,hp⟩
  unfold start
  rw [dif_pos hexists]
  exact is_start_unique w _ p (Classical.choose_spec hexists) hp

def parameterCoordinates (p : ℝ × ℝ) : ℝ × ℝ := (cutoff p.1,1/p.2)
def inverseCoordinates (q : ℝ × ℝ) : ℝ × ℝ := (-Real.log q.1/Real.log 2,1/q.2)
def empiricalSummary {n : ℕ} (w : Fin n → ℕ) : ℝ × ℝ :=
  (emp w (fun k => summary k 0),emp w (fun k => summary k 1))

lemma coordinates_inverse (a θ : ℝ) (ha : 0<a) (hθ : 0<θ) :
    parameterCoordinates (inverseCoordinates (a,θ))=(a,θ) := by
  apply Prod.ext
  · change (2:ℝ)^(-(-Real.log a/Real.log 2))=a
    rw [Real.rpow_def_of_pos (by norm_num)]
    have exponent : Real.log 2*(-(-Real.log a/Real.log 2))=Real.log a := by
      field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
    rw [exponent,Real.exp_log ha]
  · change 1/(1/θ)=θ
    field_simp

lemma inverse_coordinates_positive (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    0<(inverseCoordinates (a,θ)).1 ∧ 0<(inverseCoordinates (a,θ)).2 := by
  exact ⟨div_pos (neg_pos.mpr (Real.log_neg ha hb)) (Real.log_pos (by norm_num)),one_div_pos.mpr hθ⟩

lemma inverse_moment_is_start {n : ℕ} (w : Fin n → ℕ) (a θ : ℝ)
    (ha : 0<a) (hb : a<1) (hθ : 0<θ) (fit : momentMap (a,θ)=empiricalSummary w) :
    isStart w (inverseCoordinates (a,θ)) := by
  have valid := inverse_coordinates_positive a θ ha hb hθ
  refine ⟨valid.1,valid.2,?_⟩
  intro i
  have coord := coordinates_inverse a θ ha hθ
  have first := congrArg Prod.fst coord
  have second := congrArg Prod.snd coord
  change cutoff (inverseCoordinates (a,θ)).1=a at first
  change 1/(inverseCoordinates (a,θ)).2=θ at second
  fin_cases i
  · change singleton (cutoff (inverseCoordinates (a,θ)).1) (1/(inverseCoordinates (a,θ)).2)=_
    rw [first,second]
    exact congrArg Prod.fst fit
  · change meanSize (cutoff (inverseCoordinates (a,θ)).1) (1/(inverseCoordinates (a,θ)).2)=_
    rw [first,second]
    exact congrArg Prod.snd fit

lemma inverse_parameter_coordinates (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) :
    inverseCoordinates (parameterCoordinates (t,ρ))=(t,ρ) := by
  apply Prod.ext
  · change -Real.log ((2:ℝ)^(-t))/Real.log 2=t
    rw [Real.log_rpow (by norm_num)]
    field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  · change 1/(1/ρ)=ρ
    field_simp

lemma inverse_coordinates_differentiableAt (a θ : ℝ) (ha : 0<a) (hθ : 0<θ) :
    DifferentiableAt ℝ inverseCoordinates (a,θ) := by
  unfold inverseCoordinates
  fun_prop (disch := positivity)

/-- A quantitative local bound for the actual chosen moment start, including the fallback rule. -/
lemma exists_moment_start_bound (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ y in nhds (momentMap (parameterCoordinates (t,ρ))),
      ∀ (n : ℕ) (w : Fin n → ℕ),empiricalSummary w=y →
        ‖start w-(t,ρ)‖≤C*‖y-momentMap (parameterCoordinates (t,ρ))‖ := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have hθ : 0<1/ρ := one_div_pos.mpr hρ
  obtain ⟨g,C,hC,image,cont,good⟩ := exists_local_moment_inverse (cutoff t) (1/ρ) ha hb hθ
  have icoord := inverse_coordinates_differentiableAt (cutoff t) (1/ρ) ha hθ
  obtain ⟨D,dbound⟩ := Asymptotics.isBigO_iff.mp icoord.isBigO_sub
  have pulled : ∀ᶠ y in nhds (momentMap (cutoff t,1/ρ)),
      ‖inverseCoordinates (g y)-inverseCoordinates (cutoff t,1/ρ)‖≤D*‖g y-(cutoff t,1/ρ)‖ := by
    have gtend := cont.tendsto
    rw [image] at gtend
    exact gtend dbound
  refine ⟨(|D|+1)*C,mul_pos (by positivity) hC,?_⟩
  filter_upwards [good,pulled] with y hy hp
  intro n w hw
  obtain ⟨fit,valid,bound⟩ := hy
  have actual : start w=inverseCoordinates (g y) := by
    apply start_eq_of_is_start
    have fits : momentMap (g y)=empiricalSummary w := fit.trans hw.symm
    exact inverse_moment_is_start w (g y).1 (g y).2 valid.1 valid.2.1 valid.2.2 fits
  rw [actual]
  have truth : inverseCoordinates (cutoff t,1/ρ)=(t,ρ) := inverse_parameter_coordinates t ρ ht hρ
  rw [← truth]
  change ‖inverseCoordinates (g y)-inverseCoordinates (cutoff t,1/ρ)‖≤
    ((|D|+1)*C)*‖y-momentMap (parameterCoordinates (inverseCoordinates (cutoff t,1/ρ)))‖
  rw [coordinates_inverse (cutoff t) (1/ρ) ha hθ]
  calc
    _ ≤ D*‖g y-(cutoff t,1/ρ)‖ := hp
    _ ≤ (|D|+1)*‖g y-(cutoff t,1/ρ)‖ :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) (norm_nonneg _)
    _ ≤ (|D|+1)*(C*‖y-momentMap (cutoff t,1/ρ)‖) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring

end YuleFit
