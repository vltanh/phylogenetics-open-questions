import LossThreshold.Encoding

namespace LossThreshold
open scoped BigOperators

variable {I B V : Type*} [Fintype I] [Fintype B] [DecidableEq B]

theorem discard_nonpositive (P : Posterior I B) (a : ℚ)
    (C S : Finset B) (hout : ∀ b, b ∉ C → marginal P b ≤ a) :
    risk P a (S ∩ C) ≤ risk P a S := by
  rw [risk_decomposition, risk_decomposition]
  apply sub_le_sub_left
  unfold gain
  apply Finset.sum_le_sum
  intro b _
  by_cases hs : b ∈ S <;> by_cases hc : b ∈ C
  · simp [hs,hc]
  · have h := hout b hc
    simp only [hs,hc,Finset.mem_inter,and_false,if_false,if_true]
    linarith
  · simp [hs,hc]
  · simp [hs,hc]

variable [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (hK : 0 < K)

include hK in
/-- A dominating independent set prevents every absent candidate in every refinement. -/
theorem dominating_refinement_exact (S : Finset V)
    (hdom : ∀ v, v ∉ S → ∃ w ∈ S, G.Adj v w)
    (H : Finset (Finset (Taxon V K))) (hH : Hierarchy H)
    (hbase : encode G K S ⊆ H) (v : V) :
    cluster G K v ∈ H ↔ v ∈ S := by
  constructor
  · intro hv
    by_contra hn
    obtain ⟨w,hw,he⟩ := hdom v hn
    have hwH := hbase (Finset.mem_image.mpr ⟨w,hw,rfl⟩)
    have hc := hH hv hwH (fun h => he.ne (cluster_injective G K hK h))
    exact (cluster_compatible_iff G K hK v w he.ne).mp hc he
  · intro hv
    exact hbase (Finset.mem_image.mpr ⟨v,hv,rfl⟩)

include hK in
/-- Supports determine the risk on encoded reports, regardless of refinements. -/
theorem refined_risk (P : Posterior I (Finset (Taxon V K))) (a p : ℚ)
    (hregular : ∀ v, marginal P (cluster G K v) = p) (S : Finset V) :
    risk P a (encode G K S) = baseline P a - (p-a) * S.card := by
  rw [risk_decomposition, gain_eq_sum, encode, Finset.sum_image]
  · simp_rw [hregular]
    simp [mul_comm, sub_mul]
  · intro v hv w hw he
    exact cluster_injective G K hK he

theorem refined_project_risk (P : Posterior I (Finset (Taxon V K))) (a : ℚ)
    (hout : ∀ A, A ∉ encode G K Finset.univ → marginal P A ≤ a)
    (H : Finset (Finset (Taxon V K))) :
    risk P a (encode G K (selected G K H)) ≤ risk P a H := by
  rw [encode_selected]
  exact discard_nonpositive P a (encode G K Finset.univ) H hout

include hK in
theorem refined_order (P : Posterior I (Finset (Taxon V K))) (a p : ℚ)
    (ha : a < p) (hregular : ∀ v, marginal P (cluster G K v) = p)
    (S T : Finset V) :
    risk P a (encode G K S) ≤ risk P a (encode G K T) ↔ T.card ≤ S.card := by
  rw [refined_risk G K hK P a p hregular S,
    refined_risk G K hK P a p hregular T]
  have hw : 0 < p-a := sub_pos.mpr ha
  constructor
  · intro h
    have hm : (p-a)*(T.card : ℚ) ≤ (p-a)*(S.card : ℚ) := by linarith
    have hn := (mul_le_mul_iff_right₀ hw).mp hm
    exact_mod_cast hn
  · intro h
    have hn : (T.card : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast h
    have hm := (mul_le_mul_iff_right₀ hw).mpr hn
    linarith

include hK in
/-- Binary-posterior reduction: all noncandidate supports below the penalty suffice. -/
theorem refined_minimizer (P : Posterior I (Finset (Taxon V K))) (a p : ℚ)
    (ha : a < p) (hregular : ∀ v, marginal P (cluster G K v) = p)
    (hout : ∀ A, A ∉ encode G K Finset.univ → marginal P A ≤ a)
    (S : Finset V) (hS : Independent G S)
    (hmax : ∀ T, Independent G T → T.card ≤ S.card) :
    Hierarchy (encode G K S) ∧
      ∀ H, Hierarchy H → risk P a (encode G K S) ≤ risk P a H := by
  refine ⟨(hierarchy_encode_iff G K hK S).mpr hS, ?_⟩
  intro H hH
  have hc := hmax (selected G K H) (selected_independent G K hK H hH)
  exact le_trans ((refined_order G K hK P a p ha hregular S _).mpr hc)
    (refined_project_risk G K P a hout H)

include hK in
/-- Any optimizer yields an independent set at least as large as every competitor. -/
theorem refined_optimizer_extracts_maximum
    (P : Posterior I (Finset (Taxon V K))) (a p : ℚ) (ha : a < p)
    (hregular : ∀ v, marginal P (cluster G K v) = p)
    (hout : ∀ A, A ∉ encode G K Finset.univ → marginal P A ≤ a)
    (H : Finset (Finset (Taxon V K))) (hH : Hierarchy H)
    (hopt : ∀ S, Independent G S → risk P a H ≤ risk P a (encode G K S)) :
    Independent G (selected G K H) ∧
      ∀ S, Independent G S → S.card ≤ (selected G K H).card := by
  refine ⟨selected_independent G K hK H hH, ?_⟩
  intro S hS
  apply (refined_order G K hK P a p ha hregular _ S).mp
  exact le_trans (refined_project_risk G K P a hout H) (hopt S hS)

end LossThreshold
