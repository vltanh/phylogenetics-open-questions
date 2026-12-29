module
public import FixedTaxonLikelihood.ExampleDefs
public import FixedTaxonLikelihood.Model

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

/-- `prop:quartet` The labeled site probability on the face where all pendant transitions are identities. -/
theorem face_value (x : ℝ) (a b : Fin 4) :
    eval₂ (algebraMap ℚ ℝ) (quartetFace x) (site quartetPlan ![a,a,b,b]) =
      if a = b then (1+3*x)/16 else (1-x)/16 := by
  simp [quartetPlan,site,pruning,channel_eval,quartetFace, mul_ite,ite_mul]
  split <;> ring

lemma best_conditions (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    bestEdge a b ∈ Set.Ico 0 1 ∧
      ∀ y ∈ Set.Icc (0:ℝ) 1, (y - bestEdge a b) *
        (3*(a:ℝ)-b-3*(a+(b:ℝ))*bestEdge a b) ≤ 0 := by
  have hp : 0 < 3*((a : ℝ) + b) := by positivity
  unfold bestEdge
  rcases le_total (3*(a:ℝ)-b) 0 with h|h
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg h hp.le)]
    exact ⟨⟨le_rfl, zero_lt_one⟩, fun y hy => by simpa using mul_nonpos_of_nonneg_of_nonpos hy.1 h⟩
  · rw [max_eq_right (div_nonneg h hp.le)]
    refine ⟨⟨div_nonneg h hp.le, (div_lt_iff₀ hp).mpr ?_⟩, ?_⟩
    · have hb' : 0 < (b:ℝ) := by positivity
      linarith
    · intro y hy
      rw [mul_div_cancel₀ _ hp.ne', sub_self, mul_zero]

/-- `prop:quartet` The true closed-face optimum is unique, including the zero-attenuation case. -/
theorem face_optimum (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    bestEdge a b ∈ Set.Icc (0:ℝ) 1 ∧
      ∀ y ∈ Set.Icc (0:ℝ) 1, y ≠ bestEdge a b → edgeScore a b y < edgeScore a b (bestEdge a b) := by
  let x := bestEdge a b
  obtain ⟨hx, hscore⟩ := best_conditions a b ha hb
  refine ⟨Set.Ico_subset_Icc_self hx,fun y hy hne => ?_⟩
  have hx₀ : 0 ≤ x := hx.1
  have hx₁ : x < 1 := hx.2
  have ha' : 0 < (a:ℝ) := by positivity
  have hb' : 0 < (b:ℝ) := by positivity
  have hp : 0 < 1+3*x := by linarith
  have hq : 0 < 1-x := sub_pos.mpr hx₁
  have hy₀ := hy.1
  change edgeScore a b y < edgeScore a b x
  rcases eq_or_lt_of_le hy.2 with h|h
  · rw [h]
    simp only [edgeScore,sub_self,zero_div,zero_pow hb.ne',mul_zero]
    positivity
  have hu : 0 < 1+3*y := by linarith
  have hv : 0 < 1-y := sub_pos.mpr h
  have h1 := Real.log_lt_sub_one_of_pos (div_pos hu hp)
    (by intro he; rw [div_eq_one_iff_eq hp.ne'] at he; apply hne; change y = x; linarith)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hv hq)
  rw [Real.log_div hu.ne' hp.ne'] at h1
  rw [Real.log_div hv.ne' hq.ne'] at h2
  have hw : (a:ℝ)*((1+3*y)/(1+3*x)-1) + (b:ℝ)*((1-y)/(1-x)-1) ≤ 0 := by
    have hs : (y-x)*(3*(a:ℝ)-b-3*(a+(b:ℝ))*x) ≤ 0 := hscore y hy
    field_simp
    linarith
  unfold edgeScore
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow,Real.log_div hu.ne' (by norm_num : (16:ℝ) ≠ 0),
    Real.log_div hp.ne' (by norm_num : (16:ℝ) ≠ 0),Real.log_div hv.ne' (by norm_num : (16:ℝ) ≠ 0),
    Real.log_div hq.ne' (by norm_num : (16:ℝ) ≠ 0)]
  linarith only [hw, mul_lt_mul_of_pos_left h1 ha', mul_le_mul_of_nonneg_left h2 hb'.le]

end FixedTaxonLikelihoodProof
