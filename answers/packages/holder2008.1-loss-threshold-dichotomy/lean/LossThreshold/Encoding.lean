import LossThreshold.Consensus

namespace LossThreshold
open scoped BigOperators

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (hK : 0 < K)

include hK in
theorem cluster_injective : Function.Injective (cluster G K) := by
  intro v w h
  let i : Fin K := ⟨0, hK⟩
  have hm : (Sum.inr (Sum.inl (v, i)) : Taxon V K) ∈ cluster G K w := by
    rw [← h]
    simp [cluster]
  simpa [cluster] using hm

include hK in
theorem cluster_not_subset (v w : V) (hne : v ≠ w) :
    ¬cluster G K v ⊆ cluster G K w := by
  intro hs
  let i : Fin K := ⟨0, hK⟩
  have hm := hs (show (Sum.inr (Sum.inl (v, i)) : Taxon V K) ∈ cluster G K v by
    simp [cluster])
  exact hne (by simpa [cluster] using hm)

/-- Edge markers encode exactly graph adjacency, without a realizability assumption. -/
theorem cluster_disjoint_iff (v w : V) (hne : v ≠ w) :
    Disjoint (cluster G K v) (cluster G K w) ↔ ¬G.Adj v w := by
  constructor
  · intro hd he
    have hv : (Sum.inr (Sum.inr (v,w)) : Taxon V K) ∈ cluster G K v := by
      simp [cluster, he]
    have hw : (Sum.inr (Sum.inr (v,w)) : Taxon V K) ∈ cluster G K w := by
      simp [cluster, he]
    exact Finset.disjoint_left.mp hd hv hw
  · intro he
    apply Finset.disjoint_left.mpr
    intro z hv hw
    cases z with
    | inl z => simpa [cluster] using hv
    | inr z =>
      cases z with
      | inl z =>
        obtain ⟨u,i⟩ := z
        have huv : u = v := by simpa [cluster] using hv
        have huw : u = w := by simpa [cluster] using hw
        exact hne (huv.symm.trans huw)
      | inr z =>
        obtain ⟨u,t⟩ := z
        have hv' : G.Adj u t ∧ (u=v ∨ t=v) := by simpa [cluster] using hv
        have hw' : G.Adj u t ∧ (u=w ∨ t=w) := by simpa [cluster] using hw
        rcases hv'.2 with huv | htv <;> rcases hw'.2 with huw | htw
        · exact hne (huv.symm.trans huw)
        · exact he (by simpa [huv,htw] using hv'.1)
        · have h : G.Adj w v := by simpa [huw,htv] using hv'.1
          exact he h.symm
        · exact hne (htv.symm.trans htw)

include hK in
theorem cluster_compatible_iff (v w : V) (hne : v ≠ w) :
    Compatible (cluster G K v) (cluster G K w) ↔ ¬G.Adj v w := by
  unfold Compatible
  rw [cluster_disjoint_iff G K v w hne]
  simp [cluster_not_subset G K hK v w hne,
    cluster_not_subset G K hK w v hne.symm]

include hK in
/-- Thus encoded posterior states and reports are actual compatible clade systems. -/
theorem hierarchy_encode_iff (S : Finset V) :
    Hierarchy (encode G K S) ↔ Independent G S := by
  constructor
  · intro h v hv w hw hne
    have hc := h (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
      (Finset.mem_image.mpr ⟨w,hw,rfl⟩)
      (fun he => hne (cluster_injective G K hK he))
    exact (cluster_compatible_iff G K hK v w hne).mp hc
  · intro h A hA B hB hne
    rcases Finset.mem_image.mp hA with ⟨v,hv,rfl⟩
    rcases Finset.mem_image.mp hB with ⟨w,hw,rfl⟩
    have hvw : v ≠ w := fun he => hne (congrArg (cluster G K) he)
    exact (cluster_compatible_iff G K hK v w hvw).mpr (h v hv w hw hvw)

include hK in
theorem encoded_marginal (P : Posterior I V) (v : V) :
    marginal (encodedPosterior G K P) (cluster G K v) = marginal P v := by
  have hm (i : I) : cluster G K v ∈ encode G K (P.state i) ↔ v ∈ P.state i := by
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨w,hw,he⟩
      exact cluster_injective G K hK he ▸ hw
    · intro h
      exact Finset.mem_image.mpr ⟨v,h,rfl⟩
  simp only [marginal, encodedPosterior, hm]

theorem encoded_other_zero (P : Posterior I V) (A : Finset (Taxon V K))
    (hA : A ∉ encode G K Finset.univ) :
    marginal (encodedPosterior G K P) A = 0 := by
  have hm (i : I) : A ∉ encode G K (P.state i) := by
    intro h
    rcases Finset.mem_image.mp h with ⟨v,hv,he⟩
    exact hA (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,he⟩)
  simp [marginal, encodedPosterior, hm]

theorem encode_selected (H : Finset (Finset (Taxon V K))) :
    encode G K (selected G K H) = H ∩ encode G K Finset.univ := by
  classical
  ext A
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨v,hv,rfl⟩
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hv).2,
      Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩
  · intro h
    obtain ⟨hH,hC⟩ := Finset.mem_inter.mp h
    rcases Finset.mem_image.mp hC with ⟨v,hv,rfl⟩
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hH⟩,rfl⟩

include hK in
theorem selected_independent (H : Finset (Finset (Taxon V K))) (hH : Hierarchy H) :
    Independent G (selected G K H) := by
  classical
  intro v hv w hw hne
  have hv' := (Finset.mem_filter.mp hv).2
  have hw' := (Finset.mem_filter.mp hw).2
  have hc := hH hv' hw' (fun he => hne (cluster_injective G K hK he))
  exact (cluster_compatible_iff G K hK v w hne).mp hc

theorem gain_eq_sum {J B : Type*} [Fintype J] [Fintype B] [DecidableEq B]
    (P : Posterior J B) (a : ℚ) (S : Finset B) :
    gain P a S = ∑ b ∈ S, (marginal P b-a) := by
  unfold gain
  rw [← Finset.sum_filter]
  congr 1
  ext b
  simp

include hK in
/-- A regular independent-set cover produces equal, realizable split marginals. -/
theorem encoded_risk (P : Posterior I V) (a p : ℚ)
    (hregular : ∀ v, marginal P v = p) (S : Finset V) :
    risk (encodedPosterior G K P) a (encode G K S) =
      baseline (encodedPosterior G K P) a - (p-a) * S.card := by
  rw [risk_decomposition, gain_eq_sum, encode, Finset.sum_image]
  · simp_rw [encoded_marginal G K hK P, hregular]
    simp [mul_comm, sub_mul]
  · intro v hv w hw he
    exact cluster_injective G K hK he

/-- Extraction works for every hierarchy, including clades absent from the sample. -/
theorem project_risk (P : Posterior I V) (a : ℚ) (ha : 0 ≤ a)
    (H : Finset (Finset (Taxon V K))) :
    risk (encodedPosterior G K P) a (encode G K (selected G K H)) ≤
      risk (encodedPosterior G K P) a H := by
  rw [encode_selected]
  exact discard_unobserved _ a ha (encode G K Finset.univ) H
    (encoded_other_zero G K P)

include hK in
theorem encoded_order (P : Posterior I V) (a p : ℚ) (ha : a < p)
    (hregular : ∀ v, marginal P v = p) (S T : Finset V) :
    risk (encodedPosterior G K P) a (encode G K S) ≤
      risk (encodedPosterior G K P) a (encode G K T) ↔ T.card ≤ S.card := by
  rw [encoded_risk G K hK P a p hregular S,
    encoded_risk G K hK P a p hregular T]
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
/-- Exact correspondence with maximum independent set, not just a lower bound. -/
theorem maximum_independent_minimizes (P : Posterior I V) (a p : ℚ)
    (ha0 : 0 ≤ a) (hap : a < p) (hregular : ∀ v, marginal P v = p)
    (S : Finset V) (hS : Independent G S)
    (hmax : ∀ T, Independent G T → T.card ≤ S.card) :
    Hierarchy (encode G K S) ∧
      ∀ H, Hierarchy H → risk (encodedPosterior G K P) a (encode G K S) ≤
        risk (encodedPosterior G K P) a H := by
  refine ⟨(hierarchy_encode_iff G K hK S).mpr hS, ?_⟩
  intro H hH
  have hc := hmax (selected G K H) (selected_independent G K hK H hH)
  exact le_trans ((encoded_order G K hK P a p hap hregular S _).mpr hc)
    (project_risk G K P a ha0 H)

end LossThreshold
