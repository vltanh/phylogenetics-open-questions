module

public import SmallDuplication.LowILS

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace SmallDuplication

private lemma eval_moment {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℕ) (f : Ω → ℝ) (hf : Integrable f P) (i : Fin k) :
    (∫ xs, f (xs i) ∂Measure.pi (fun _ : Fin k => P)) = ∫ ω, f ω ∂P := by
  have he := measurePreserving_eval (fun _ : Fin k => P) i
  have hm : AEStronglyMeasurable f ((Measure.pi (fun _ : Fin k => P)).map (Function.eval i)) := by
    rw [he.map_eq]
    exact hf.aestronglyMeasurable
  exact (integral_map he.measurable.aemeasurable hm).symm.trans (by rw [he.map_eq])

private lemma one_sample_risk {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℕ) (hk : 0 < k)
    (X : Ω → ℝ) (δ M : ℝ) (hδ : 0 < δ)
    (hi : Integrable X P) (hs : Integrable (fun ω => X ω ^ 2) P)
    (mean : δ ≤ ∫ ω, X ω ∂P) (second : (∫ ω, X ω ^ 2 ∂P) ≤ M) :
    (Measure.pi (fun _ : Fin k => P)).real {xs | (∑ j, X (xs j)) ≤ 0} ≤
      M / ((k : ℝ) * δ ^ 2) := by
  let ν := Measure.pi (fun _ : Fin k => P)
  let Y := fun (i : Fin k) (xs : Fin k → Ω) => X (xs i)
  let S := fun xs => ∑ i, Y i xs
  have hind : iIndepFun Y ν := iIndepFun_pi (μ := fun _ : Fin k => P)
    (X := fun _ => X) (fun _ => hi.aemeasurable)
  have hsq (i : Fin k) : MemLp (Y i) 2 ν := by
    have he := measurePreserving_eval (fun _ : Fin k => P) i
    have ht : Integrable (Y i) ν := he.integrable_comp_of_integrable hi
    exact (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mpr
      (he.integrable_comp_of_integrable hs)
  have hS : MemLp S 2 ν := memLp_finsetSum _ (fun i _ => hsq i)
  have hmean : (k : ℝ) * δ ≤ ∫ xs, S xs ∂ν := by
    unfold S
    rw [integral_finsetSum _ (fun i _ => (hsq i).integrable (by norm_num))]
    have h (i : Fin k) : δ ≤ ∫ xs, Y i xs ∂ν := mean.trans_eq (eval_moment P k X hi i).symm
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have hv : Var[S; ν] ≤ (k : ℝ) * M := by
    rw [show S = ∑ i, Y i by ext z; simp [S], IndepFun.variance_sum (fun i _ => hsq i)
      (fun _ _ _ _ h => hind.indepFun h)]
    have h (i : Fin k) : Var[Y i; ν] ≤ M :=
      (variance_le_expectation_sq (hsq i).aestronglyMeasurable).trans
        ((eval_moment P k _ hs i).trans_le second)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have ht : 0 < (k : ℝ) * δ := by positivity
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hS ht)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at he
  refine (measureReal_mono ?_).trans (he.trans ?_)
  · intro xs hxs
    change S xs ≤ 0 at hxs
    change (k : ℝ) * δ ≤ |S xs - ∫ z, S z ∂ν|
    exact le_trans (by linarith only [hmean, hxs]) (neg_le_abs _)
  · exact (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq (by field_simp)

private lemma sampling_set {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) [IsProbabilityMeasure C.law]
    (hm : MeasurableSet (nonemptyOutcomes C)) (hp : 0 < (C.law (nonemptyOutcomes C)).toReal)
    (keepOnlyNonempty : Bool) (k : ℕ) :
    ∃ A : Set Ω, MeasurableSet A ∧ 0 < C.law.real A ∧ nonemptyOutcomes C ⊆ A ∧
      independentFamilies C keepOnlyNonempty k =
        Measure.pi fun _ : Fin k => ProbabilityTheory.cond C.law A := by
  cases keepOnlyNonempty with
  | false =>
    refine ⟨Set.univ, MeasurableSet.univ, by simp, Set.subset_univ _, ?_⟩
    simp [independentFamilies]
  | true => exact ⟨nonemptyOutcomes C, hm, hp, Set.Subset.rfl, rfl⟩

theorem independent_probability {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) [IsProbabilityMeasure C.law]
    (hm : MeasurableSet (nonemptyOutcomes C)) (hp : 0 < (C.law (nonemptyOutcomes C)).toReal)
    (keepOnlyNonempty : Bool) (k : ℕ) :
    IsProbabilityMeasure (independentFamilies C keepOnlyNonempty k) := by
  obtain ⟨A, _, ha, _, hA⟩ := sampling_set C hm hp keepOnlyNonempty k
  have : IsProbabilityMeasure (ProbabilityTheory.cond C.law A) :=
    cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp ha).1.ne'
  rw [hA]
  infer_instance

private lemma cond_moment {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (A : Set Ω)
    (hp : 0 < P.real A) (f : Ω → ℝ) (hi : Integrable f P)
    (hz : ∀ ω, ω ∉ A → f ω = 0) :
    Integrable f (ProbabilityTheory.cond P A) ∧
    (∫ ω, f ω ∂ProbabilityTheory.cond P A) = (∫ ω, f ω ∂P) / P.real A := by
  have hn : P A ≠ 0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  refine ⟨hi.restrict.smul_measure (ENNReal.inv_ne_top.mpr hn), ?_⟩
  rw [ProbabilityTheory.cond, integral_smul_measure,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz, ENNReal.toReal_inv,
    smul_eq_mul, measureReal_def, div_eq_mul_inv, mul_comm]

theorem sample_risk {Ω I : Type} [MeasurableSpace Ω] [Fintype I] {n k : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) [IsProbabilityMeasure C.law]
    (hm : MeasurableSet (nonemptyOutcomes C))
    (hp : 0 < (C.law (nonemptyOutcomes C)).toReal)
    (hk : 0 < k) (keepOnlyNonempty : Bool) (X : I → Ω → ℝ)
    (δ M : ℝ) (hδ : 0 < δ)
    (hi : ∀ i, Integrable (X i) C.law)
    (hs : ∀ i, Integrable (fun ω => X i ω ^ 2) C.law)
    (hz : ∀ i ω, ω ∉ nonemptyOutcomes C → X i ω = 0)
    (mean : ∀ i, δ ≤ ∫ ω, X i ω ∂C.law)
    (second : ∀ i, (∫ ω, X i ω ^ 2 ∂C.law) ≤ M) :
    (independentFamilies C keepOnlyNonempty k {xs | ∃ i, (∑ j, X i (xs j)) ≤ 0}).toReal ≤
      (Fintype.card I : ℝ) * M / ((k : ℝ) * δ ^ 2) := by
  obtain ⟨A, _, ha, hsub, hA⟩ := sampling_set C hm hp keepOnlyNonempty k
  let P := ProbabilityTheory.cond C.law A
  let p := C.law.real A
  have hp' : 0 < p := ha
  have hcap : p ≤ 1 := measureReal_le_one
  have : IsProbabilityMeasure P := cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp ha).1.ne'
  have bound (i : I) :
      (Measure.pi (fun _ : Fin k => P)).real {xs | (∑ j, X i (xs j)) ≤ 0} ≤
        M / ((k : ℝ) * δ ^ 2) := by
    have hz' (ω) (hw : ω ∉ A) : X i ω = 0 := hz i ω (fun h => hw (hsub h))
    obtain ⟨h₁, e₁⟩ := cond_moment C.law A ha (X i) (hi i) hz'
    obtain ⟨h₂, e₂⟩ := cond_moment C.law A ha (fun ω => X i ω ^ 2) (hs i)
      (fun ω h => by rw [hz' ω h, zero_pow (by decide : 2 ≠ 0)])
    have hn : 0 ≤ M := (integral_nonneg (fun ω => sq_nonneg (X i ω))).trans (second i)
    refine (one_sample_risk P k hk (X i) (δ / p) (M / p) (by positivity) h₁ h₂
      ((div_le_div_of_nonneg_right (mean i) hp'.le).trans_eq e₁.symm)
      (e₂.trans_le (div_le_div_of_nonneg_right (second i) hp'.le))).trans ?_
    calc
      _ = p * (M / ((k : ℝ) * δ ^ 2)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hcap
  rw [hA, Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun i _ => bound i)).trans_eq ?_)
  simp [mul_div_assoc]

private lemma match_subset {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split) (hn : 4 ≤ n) :
    completeMatch C S ⊆ nonemptyOutcomes C := by
  classical
  intro ω h
  obtain ⟨u, hu, _⟩ := h.2.2.1 ⟨0, by omega⟩
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hu]⟩⟩

theorem nonempty_positive {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R) (hp : ValidParameters D R) :
    0 < (C.law (nonemptyOutcomes C)).toReal := by
  let _ := h.isProbability
  have hpos : 0 < (C.law (completeMatch C S)).toReal := by
    rw [h.probability_match]
    exact mul_pos (Real.exp_pos _) h.positive_match
  exact hpos.trans_le (measureReal_mono (match_subset C S hp.quartets_exist))

theorem witness_risk {Ω : Type} [MeasurableSpace Ω] {n k : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R) (hp : ValidParameters D R)
    (keepOnlyNonempty : Bool) :
    (independentFamilies C keepOnlyNonempty k {xs | ¬ ∃ i, xs i ∈ completeMatch C S}).toReal ≤
      (1 - witnessProbability C D R)^k := by
  let _ := h.isProbability
  obtain ⟨A, hm, ha, hsub, hA⟩ := sampling_set C h.nonempty_measurable
    (nonempty_positive C S D R h hp) keepOnlyNonempty k
  let P := ProbabilityTheory.cond C.law A
  have : IsProbabilityMeasure P := cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp ha).1.ne'
  have hle : witnessProbability C D R ≤ P.real (completeMatch C S) := by
    have hinc := (match_subset C S hp.quartets_exist).trans hsub
    unfold P
    rw [measureReal_def, cond_apply hm, Set.inter_eq_self_of_subset_right hinc,
      ENNReal.toReal_mul, ENNReal.toReal_inv, h.probability_match]
    exact le_mul_of_one_le_left (mul_pos (Real.exp_pos _) h.positive_match).le
      (one_le_inv₀ ha |>.mpr measureReal_le_one)
  have he : {xs : Fin k → Ω | ¬ ∃ i, xs i ∈ completeMatch C S} =
      Set.univ.pi (fun _ : Fin k => (completeMatch C S)ᶜ) := by
    ext xs
    simp [Set.mem_pi]
  rw [hA, he, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow]
  change P.real (completeMatch C S)ᶜ ^ k ≤ _
  apply pow_le_pow_left₀ measureReal_nonneg
  rw [probReal_compl_eq_one_sub h.complete_measurable]
  exact sub_le_sub_left hle _

end SmallDuplication
