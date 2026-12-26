module
public import YuleFit.ScoreGram
@[expose] public noncomputable section
namespace YuleFit

def centeredSummary (t ρ : ℝ) (k : ℕ) : Vec := fun i => summary k i-means t ρ i

lemma cutoff_valid (t : ℝ) (ht : 0<t) : 0<cutoff t ∧ cutoff t<1 := by
  constructor
  · exact Real.rpow_pos_of_pos (by norm_num) _
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr ht)

lemma growth_nat_size : LinearGrowth (fun k : ℕ => (k+1:ℝ)) := by
  refine ⟨1,zero_le_one,fun k => ?_⟩
  rw [Real.norm_of_nonneg (by positivity : 0≤(k+1:ℝ)),one_mul]

lemma growth_singleton : LinearGrowth (fun k : ℕ => if k=0 then (1:ℝ) else 0) := by
  refine ⟨1,zero_le_one,fun k => ?_⟩
  by_cases zero : k=0
  · subst k
    norm_num
  · simp only [if_neg zero,norm_zero,one_mul]
    positivity

lemma centered_summary_growth (t ρ : ℝ) (i : Fin 2) :
    LinearGrowth (fun k => centeredSummary t ρ k i) := by
  fin_cases i
  · change LinearGrowth (fun k => (if k=0 then (1:ℝ) else 0)-means t ρ 0)
    exact growth_sub growth_singleton (growth_const _)
  · change LinearGrowth (fun k => (k+1:ℝ)-means t ρ 1)
    exact growth_sub growth_nat_size (growth_const _)

lemma summary_covariance_gram (t ρ : ℝ) :
    summaryCov t ρ=modelGram (cutoff t) (1/ρ) (centeredSummary t ρ) := by rfl

lemma summary_linear_witness (t ρ : ℝ) (v : Vec) (hv : v≠0) :
    ∃ k : ℕ,rowLinear (centeredSummary t ρ) v k≠0 := by
  by_contra! all
  have e0 := all 0
  have e1 := all 1
  have e2 := all 2
  simp [rowLinear,centeredSummary,summary] at e0 e1 e2
  have second : v 1=0 := by linarith [e1,e2]
  have first : v 0=0 := by rw [second] at e0 e1; nlinarith [e0,e1]
  apply hv
  funext i
  fin_cases i <;> simp [first,second]

lemma summary_covariance_posDef (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) : (summaryCov t ρ).PosDef := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have hθ : 0<1/ρ := one_div_pos.mpr hρ
  rw [summary_covariance_gram]
  apply model_gram_posDef _ _ ha hb hθ _ (centered_summary_growth t ρ)
  intro v hv
  exact model_inner_self_positive _ _ ha hb hθ
    (row_linear_growth _ (centered_summary_growth t ρ) v) (summary_linear_witness t ρ v hv)

end YuleFit
