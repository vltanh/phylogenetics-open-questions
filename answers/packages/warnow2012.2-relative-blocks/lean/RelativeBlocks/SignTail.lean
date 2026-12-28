module
public import RelativeBlocks.Signs

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

lemma marginal_bound {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ι) (hf : ∀ i, MeasurableSet {w | f w = i})
    (E : Set Ω) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ i, μ.real (E ∩ {w | f w = i}) ≤ a * μ.real {w | f w = i}) :
    μ.real E ≤ a := by
  let H := fun i => {w | f w = i}
  have hu : ⋃ i, H i = Set.univ := by ext w; simp [H]
  have hd : Pairwise (Function.onFun Disjoint H) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun w hi hj =>
      hij ((show f w = i from hi).symm.trans hj)
  apply ENNReal.toReal_le_of_le_ofReal ha
  refine (measure_mono (s := E) (t := ⋃ i, E ∩ H i) ?_).trans
    ((measure_iUnion_le _).trans ?_)
  · intro w hw; exact Set.mem_iUnion.mpr ⟨f w,hw,rfl⟩
  calc
    _ ≤ ∑' i, ENNReal.ofReal a * μ (H i) := by
      apply tsum_le_tsum
      intro i
      have h' := ENNReal.ofReal_le_ofReal (h i)
      rw [ENNReal.ofReal_mul ha,measureReal_def,measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ _),ENNReal.ofReal_toReal (measure_ne_top μ _)] at h'
      exact h'
    _ = _ := by rw [ENNReal.tsum_mul_left,← measure_iUnion hd hf,hu,measure_univ,mul_one]

lemma discrepancy_eq {Ω : Type*} {P : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (k b : ℕ) (hb : 0 < b) (w u : Ω) (hm : Monotone (fun i => P i w))
    (he : history P k w = history P k u) :
    discrepancy P Y k b w = energy b (mismatch (fun i => P i u) k b Y w) := by
  have hp (i) (hi : i ≤ k) : P i w = P i u := congrFun he ⟨i,Nat.lt_succ_of_le hi⟩
  unfold discrepancy energy
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [Pi.sub_apply,family_block _ _ _ _ _ _ hm]
  unfold measured mismatch
  rw [hp k le_rfl,hp _ (cut_le hb hj'.le),hp _ (cut_le hb hj')]

/-- `lem:signs` Markov bound after averaging over the observed length histories. -/
theorem discrepancy_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ} (h : signModel μ P Y)
    (k b : ℕ) (hb : 0 < b) (D t : ℝ) (hD : 0 ≤ D) (ht : 0 < t) :
    μ.real {w | closeCuts k b (fun i => P i w) D ∧ t ≤ discrepancy P Y k b w} ≤
      2*b*D / t := by
  have hf (a) : MeasurableSet {w | history P k w = a} :=
    (measurableSet_singleton a).preimage (h.2.1 k)
  let E := {w | closeCuts k b (fun i => P i w) D ∧ t ≤ discrepancy P Y k b w}
  refine marginal_bound μ (history P k) hf E _ (by positivity) fun a => ?_
  let S := {w | history P k w = a}
  by_cases h0 : (E ∩ S).Nonempty
  · obtain ⟨u,⟨hd,_⟩,hu⟩ := h0
    let ν := μ.restrict S
    let e := fun w => energy b (mismatch (fun i => P i u) k b Y w)
    have hn : 0 ≤ᵐ[ν] e := ae_of_all ν fun _ => sum_nonneg (fun _ _ => sq_nonneg _)
    obtain ⟨hi,he⟩ := discrepancy_bound (h.2.2 k a) (fun i => P i u) k b D hd
    have hm : t * ν.real {w | t ≤ e w} ≤ 2*b*D * ν.real Set.univ :=
      (mul_meas_ge_le_integral_of_nonneg hn hi t).trans he
    unfold ν at hm
    rw [measureReal_restrict_apply' (hf a), measureReal_restrict_apply' (hf a),Set.univ_inter] at hm
    rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm _ t]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top μ _)) ht.le).trans hm
    intro w hw
    have hh : history P k w = history P k u :=
      (show history P k w = a from hw.2).trans (show history P k u = a from hu).symm
    exact ⟨hw.1.2.trans_eq (discrepancy_eq k b hb w u (h.1 w).2 hh), hw.2⟩
  · change μ.real (E ∩ S) ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp h0,measureReal_empty]
    exact mul_nonneg (by positivity) measureReal_nonneg

end RelativeBlocksProof
