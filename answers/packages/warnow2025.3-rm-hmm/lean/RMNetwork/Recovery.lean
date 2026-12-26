module
public import RMNetwork.Cofactor
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMLogDet
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical NNReal

private lemma countPositive {L : ℕ} {size : ℕ → ℕ}
    (hL : 0 < L) (hs : ∀ j, 0 < size j) : 0 < (siteCount size L : ℝ) := by
  exact_mod_cast Finset.sum_pos (s := range L) (f := size) (fun j _ => hs j)
    (nonempty_range_iff.mpr hL.ne')

private lemma countTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : ℕ} {size : ℕ → ℕ}
    (hS : 0 < (siteCount size L : ℝ))
    (X : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X μ)
    (hb : ∀ j ω, X j ω ∈ Set.Icc 0 (size j : ℝ)) (u : ℝ) (hu : 0 ≤ u) :
    μ.real {ω | u < |(∑ j ∈ range L, X j ω) / siteCount size L -
        ∫ v, (∑ j ∈ range L, X j v) / siteCount size L ∂μ|} ≤
      2 * Real.exp (-2 * effectiveCount size L * u ^ 2) := by
  let Z (j : ℕ) (ω : Ω) := X j ω - ∫ v, X j v ∂μ
  have iz : iIndepFun Z μ :=
    hi.comp (γ := fun _ => ℝ) (fun j x => x - ∫ v, X j v ∂μ)
      (fun _ => measurable_id.sub_const _)
  let c (j : ℕ) : ℝ≥0 := (‖(size j : ℝ) - 0‖₊ / 2) ^ 2
  have subG : ∀ j ∈ range L, HasSubgaussianMGF (Z j) (c j) μ :=
    fun j _ => hasSubgaussianMGF_of_mem_Icc (hm j).aemeasurable (ae_of_all _ (hb j))
  have h := HasSubgaussianMGF.sum_of_iIndepFun iz subG
  let t := u * siteCount size L
  have ht : 0 ≤ t := mul_nonneg hu hS.le
  have hg := h.measure_ge_le ht
  have hn := h.neg.measure_ge_le ht
  have int (j : ℕ) : Integrable (X j) μ :=
    Integrable.of_mem_Icc _ _ (hm j).aemeasurable (ae_of_all _ (hb j))
  have hc : ((∑ j ∈ range L, c j : ℝ≥0) : ℝ) =
      (∑ j ∈ range L, (size j : ℝ)^2) / 4 := by
    rw [NNReal.coe_sum, Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    simp [c]
    ring
  rw [integral_div, integral_finsetSum _ (fun j _ => int j)]
  refine le_trans (measureReal_mono ?_)
    ((measureReal_union_le _ _).trans ((add_le_add hg hn).trans ?_))
  · intro ω hw
    simp only [Set.mem_ofPred_eq] at hw
    rw [← sub_div, abs_div, abs_of_pos hS, lt_div_iff₀ hS, ← sum_sub_distrib] at hw
    exact (lt_abs.mp hw).imp le_of_lt le_of_lt
  · rw [← two_mul, hc]
    apply le_of_eq
    congr 2
    simp only [t, effectiveCount, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring

private lemma pooledTail {Ω : Type*} [MeasurableSpace Ω] {n k L : ℕ} {size : ℕ → ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hS : 0 < (siteCount size L : ℝ))
    (locus : Loci Ω size n k) (meas : ∀ j, Measurable (locus j))
    (indep : iIndepFun (fun j ω => locus j ω) μ) (u : ℝ) (hu : 0 ≤ u)
    (e : Pair n) (i h : Fin k) :
    μ.real {ω | u < |pooled locus L ω e i h - ∫ v, pooled locus L v e i h ∂μ|} ≤
      2 * Real.exp (-2 * effectiveCount size L * u ^ 2) := by
  let f (j : ℕ) (x : Fin (size j) → Fin n → Fin k) :=
    ∑ s : Fin (size j), if x s e.1.1 = i ∧ x s e.1.2 = h then (1 : ℝ) else 0
  have hm (j : ℕ) : Measurable (f j) := measurable_of_finite _
  refine countTail hS (fun j ω => f j (locus j ω))
    (fun j => (hm j).comp (meas j)) (indep.comp f hm) ?_ u hu
  intro j ω
  unfold f
  constructor
  · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  · calc
      _ ≤ ∑ _ : Fin (size j), (1 : ℝ) := by
        apply sum_le_sum
        intro s _
        split <;> norm_num
      _ = _ := by simp

private lemma pooledLaw {Ω : Type*} {n k L : ℕ} {size : ℕ → ℕ}
    (hS : 0 < (siteCount size L : ℝ)) (locus : Loci Ω size n k) (ω : Ω) (e : Pair n) :
    probabilityTable (pooled locus L ω e) := by
  constructor
  · intro i h
    refine div_nonneg ?_ hS.le
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  · unfold pooled
    simp_rw [← sum_div]
    apply (div_eq_iff hS.ne').mpr
    rw [one_mul]
    simp only [siteCount, Nat.cast_sum]
    simp_rw [sum_comm (s := (univ : Finset (Fin k))) (t := range L)]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [sum_comm (s := (univ : Finset (Fin k))) (t := (univ : Finset (Fin (size j))))]
    simp [ite_and]

private lemma readStable (x y : Fin 3 → ℝ) (Δ τ : ℝ) (ht : 0 ≤ τ) (small : 2 * τ < Δ)
    (gap : ∀ i j, x i ≠ x j → Δ ≤ |x i - x j|)
    (close : ∀ i, |y i - x i| ≤ τ / 4) :
    readTriple τ y = readTriple 0 x := by
  have strict (i j : Fin 3) (h : x i < x j) : τ < y j - y i := by
    have g := gap i j h.ne
    rw [abs_of_neg (sub_neg.mpr h)] at g
    linarith only [g, ht, small, (abs_le.mp (close i)).2, (abs_le.mp (close j)).1]
  have far (i j : Fin 3) : τ < |y i - y j| ↔ 0 < |x i - x j| := by
    rw [abs_pos, sub_ne_zero]
    constructor
    · intro h e
      have b := close i
      rw [e] at b
      rcases lt_abs.mp h with h|h <;>
        linarith only [h, ht, (abs_le.mp b).1, (abs_le.mp b).2,
          (abs_le.mp (close j)).1, (abs_le.mp (close j)).2]
    · intro h
      exact lt_abs.mpr ((lt_or_gt_of_ne h).elim
        (fun z => Or.inr (by linarith only [strict i j z]))
        (fun z => Or.inl (strict j i z)))
  have near (i j : Fin 3) : |y i - y j| ≤ τ ↔ |x i - x j| ≤ 0 :=
    le_iff_le_iff_lt_iff_lt.mpr (far i j)
  have order (i j : Fin 3) (h : 0 < |x i - x j|) : y i < y j ↔ x i < x j := by
    rw [abs_pos, sub_ne_zero] at h
    rcases lt_or_gt_of_ne h with a|a
    · exact iff_of_true (by linarith only [ht, strict i j a]) a
    · exact iff_of_false (by linarith only [ht, strict j i a]) a.not_gt
  unfold readTriple
  simp only [far, near]
  by_cases h : 0 < |x 0 - x 1| ∧ 0 < |x 0 - x 2| ∧ 0 < |x 1 - x 2|
  · have h10 : 0 < |x 1 - x 0| := by
      rw [abs_sub_comm]
      exact h.1
    simp only [order 0 1 h.1, order 0 2 h.2.1, order 1 0 h10, order 1 2 h.2.2]
  · simp only [ite_eq_right h]

private lemma pairSize (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  unfold Pair
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]


private lemma finiteGeneric
    {Ω Topology : Type*} [MeasurableSpace Ω] {n k B L : ℕ} {size : ℕ → ℕ}
    (taxa : 3 ≤ n) (alphabet : 2 ≤ k) (positiveL : 0 < L)
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (locus : Loci Ω size n k) (meas : ∀ j, Measurable (locus j))
    (indep : iIndepFun (fun j ω => locus j ω) μ)
    (target : Pair n → Table k) (tables : ∀ e, probabilityTable (target e))
    (key : Triple n → Shape) (sourceKey : populationKey target key)
    (decode : (Triple n → Option Shape) → Option Topology) (truth : Topology)
    (decodeCorrect : decode (fun t => some (key t)) = some truth)
    (Δ : ℝ) (gap : separated target Δ) (small : 2 * tolerance L < Δ)
    (C : ℝ) (hc : 0 < C)
    (lip : ∀ (A A' : Table k), probabilityTable A → probabilityTable A' →
      ∀ ε : ℝ, (∀ i h, |A i h - A' i h| ≤ ε) → |A.det - A'.det| ≤ C * ε)
    (bias : ∀ e i h, |(∫ ω, pooled locus L ω e i h ∂μ) - target e i h| ≤
      tolerance L / (8 * C)) :
    (μ {ω | estimate locus decode L ω ≠ some truth}).toReal
      ≤ 2 * (n.choose 2 : ℝ) * (k : ℝ)^2
        * Real.exp (-(effectiveCount size L * (tolerance L)^2) / (32 * (C)^2)) := by
  have _ := And.intro taxa alphabet
  have hS := countPositive positiveL (fun j => (sizes j).1)
  have ht : 0 ≤ tolerance L := by
    unfold tolerance
    positivity
  let u := tolerance L / (8 * C)
  have hu : 0 ≤ u := by
    unfold u
    positivity
  let bad (p : Pair n × Fin k × Fin k) : Set Ω := {ω |
    u < |pooled locus L ω p.1 p.2.1 p.2.2 - ∫ v, pooled locus L v p.1 p.2.1 p.2.2 ∂μ|}
  have subset : {ω | estimate locus decode L ω ≠ some truth} ⊆ ⋃ p, bad p := by
    intro ω fail
    by_contra hω
    have close (e : Pair n) (i h : Fin k) :
        |pooled locus L ω e i h - target e i h| ≤ 2 * u := by
      have smallCell : |pooled locus L ω e i h - ∫ v, pooled locus L v e i h ∂μ| ≤ u :=
        le_of_not_gt fun b => hω (Set.mem_iUnion.mpr ⟨(e,i,h), b⟩)
      rw [two_mul]
      exact (abs_sub_le _ _ _).trans (add_le_add smallCell (bias e i h))
    have stable (e : Pair n) :
        |(pooled locus L ω e).det - (target e).det| ≤ tolerance L / 4 := by
      refine (lip _ _ (pooledLaw hS locus ω e) (tables e) _ (close e)).trans ?_
      unfold u
      apply le_of_eq
      field_simp
      ring
    apply fail
    rw [← decodeCorrect, estimate]
    congr 1
    funext t
    exact (readStable _ _ Δ _ ht small (gap.2 t)
      (fun j => stable (triplePair t j))).trans (sourceKey t)
  refine (measureReal_mono (μ := μ) subset).trans
    ((measureReal_iUnion_fintype_le bad).trans ?_)
  have tail (p : Pair n × Fin k × Fin k) : μ.real (bad p) ≤
      2 * Real.exp (-2 * effectiveCount size L * u ^ 2) :=
    pooledTail hS locus meas indep u hu p.1 p.2.1 p.2.2
  refine (sum_le_sum fun p _ => tail p).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_prod,
    pairSize, Fintype.card_fin]
  push_cast
  have eq : -2 * effectiveCount size L * u ^ 2 =
      -(effectiveCount size L * tolerance L ^ 2) / (32 * C ^ 2) := by
    unfold u
    field_simp
    ring
  rw [eq]
  exact le_of_eq (by ring)

theorem finiteRecovery
    {Ω Topology : Type*} [MeasurableSpace Ω] {n k B L : ℕ} {size : ℕ → ℕ}
    (taxa : 3 ≤ n) (alphabet : 2 ≤ k) (positiveL : 0 < L)
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (locus : Loci Ω size n k) (meas : ∀ j, Measurable (locus j))
    (indep : iIndepFun (fun j ω => locus j ω) μ)
    (target : Pair n → Table k) (tables : ∀ e, probabilityTable (target e))
    (key : Triple n → Shape) (sourceKey : populationKey target key)
    (decode : (Triple n → Option Shape) → Option Topology) (truth : Topology)
    (decodeCorrect : decode (fun t => some (key t)) = some truth)
    (Δ : ℝ) (gap : separated target Δ) (small : 2 * tolerance L < Δ)
    (bias : biasWithin μ locus target L) :
    (μ {ω | estimate locus decode L ω ≠ some truth}).toReal
      ≤ 2 * (n.choose 2 : ℝ) * (k : ℝ)^2
        * Real.exp (-(effectiveCount size L * (tolerance L)^2) / (32 * (detConstant k)^2)) := by
  have hk : 1 < (k : ℝ) := by exact_mod_cast alphabet
  refine finiteGeneric taxa alphabet positiveL sizes μ locus meas indep target tables key
    sourceKey decode truth decodeCorrect Δ gap small _ ?_ (detError alphabet) bias
  unfold detConstant
  positivity

theorem improvedRecovery
    {Ω Topology : Type*} [MeasurableSpace Ω] {n k B L : ℕ} {size : ℕ → ℕ}
    (taxa : 3 ≤ n) (alphabet : 2 ≤ k) (positiveL : 0 < L)
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (locus : Loci Ω size n k) (meas : ∀ j, Measurable (locus j))
    (indep : iIndepFun (fun j ω => locus j ω) μ)
    (target : Pair n → Table k) (tables : ∀ e, probabilityTable (target e))
    (key : Triple n → Shape) (sourceKey : populationKey target key)
    (decode : (Triple n → Option Shape) → Option Topology) (truth : Topology)
    (decodeCorrect : decode (fun t => some (key t)) = some truth)
    (Δ : ℝ) (gap : separated target Δ) (small : 2 * tolerance L < Δ)
    (bias : ∀ e i h, |(∫ ω, pooled locus L ω e i h ∂μ) - target e i h| ≤
      tolerance L / (8 * ((k:ℝ) / (k:ℝ)^(k-1)))) :
    (μ {ω | estimate locus decode L ω ≠ some truth}).toReal
      ≤ 2 * (n.choose 2 : ℝ) * (k : ℝ)^2
        * Real.exp (-(effectiveCount size L * (tolerance L)^2) / (32 * ((k:ℝ) / (k:ℝ)^(k-1))^2)) := by
  have hk : 1 < (k : ℝ) := by exact_mod_cast alphabet
  have h1 := sub_pos.mpr hk
  refine finiteGeneric taxa alphabet positiveL sizes μ locus meas indep target tables key
    sourceKey decode truth decodeCorrect Δ gap small _ ?_ (detErrorSharp alphabet) bias
  positivity

end RMLogDet
