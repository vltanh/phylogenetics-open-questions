module
public import SparseQuest.Model

@[expose] public noncomputable section

namespace SparseQuest

open MeasureTheory ProbabilityTheory

theorem firstError {α β Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (probe : List β → α)
    (trueAnswer : α → β) (estimate : Ω → α → β) (L : ℕ) (η : ENNReal)
    (pointwise : ∀ i < L, let q := probe (transcript probe trueAnswer i)
      μ {ω | estimate ω q ≠ trueAnswer q} ≤ η) :
    μ {ω | transcript probe (estimate ω) L ≠ transcript probe trueAnswer L} ≤
      (L : ENNReal) * η := by
  induction L with
  | zero => simp [transcript]
  | succ k ih =>
    let q := probe (transcript probe trueAnswer k)
    have sub : {ω | transcript probe (estimate ω) (k+1) ≠ transcript probe trueAnswer (k+1)}
        ⊆ {ω | transcript probe (estimate ω) k ≠ transcript probe trueAnswer k} ∪
          {ω | estimate ω q ≠ trueAnswer q} := by
      intro ω he
      by_cases h : transcript probe (estimate ω) k = transcript probe trueAnswer k
      · right
        intro hq
        apply he
        dsimp [q] at hq
        simp only [transcript, h, hq]
      · exact Or.inl h
    refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (ih fun i hi => pointwise i (Nat.lt_succ_of_lt hi))
      (pointwise k (Nat.lt_succ_self k))

theorem confidenceContains {β : Type*} (f fh : β → ℝ)
    (truth bestObserved : β) (s : ℝ)
    (best : ∀ u, f truth ≤ f u) (bound : ∀ u, |fh u - f u| ≤ s) :
    fh truth ≤ fh bestObserved + 2 * s := by
  linarith [(abs_le.mp (bound truth)).2, (abs_le.mp (bound bestObserved)).1, best bestObserved]

theorem confidenceSingleton {β : Type*} (f fh : β → ℝ)
    (truth bestObserved : β) (s : ℝ)
    (gap : ∀ u, u ≠ truth → f truth + 4 * s < f u)
    (observed : ∀ u, fh bestObserved ≤ fh u)
    (bound : ∀ u, |fh u - f u| ≤ s) :
    {u | fh u ≤ fh bestObserved + 2 * s} = {truth} := by
  have hs := (abs_nonneg _).trans (bound truth)
  ext u
  change fh u ≤ fh bestObserved + 2 * s ↔ u = truth
  constructor
  · intro hu
    by_contra ne
    linarith [gap u ne, observed truth, (abs_le.mp (bound truth)).2, (abs_le.mp (bound u)).1]
  · rintro rfl
    apply confidenceContains f fh u bestObserved s _ bound
    intro v
    by_cases h : v = u
    · exact le_of_eq (congrArg f h.symm)
    · linarith [gap v h]

theorem scoreLipschitz {P F : Type*} [PseudoMetricSpace P] [PseudoMetricSpace F]
    (flatten : P → F) (iso : Isometry flatten) (rankSet : Set F) (x y : P) :
    |Metric.infDist (flatten x) rankSet - Metric.infDist (flatten y) rankSet| ≤ dist x y := by
  rw [← iso.dist_eq x y, ← Real.dist_eq]
  exact Metric.lipschitz_infDist_pt rankSet |>.dist_le_mul _ _ |>.trans_eq (by simp)

theorem weightedHoeffding {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (w : ι → ℝ)
    (indep : iIndepFun X μ) (meas : ∀ i, AEMeasurable (X i) μ)
    (bounds : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1) (s : ℝ) (hs : 0 ≤ s) :
    μ.real {ω | s ≤ |∑ i, w i * (X i ω - ∫ z, X i z ∂μ)|} ≤
      2 * Real.exp (-2 * s^2 / (∑ i, w i ^ 2)) := by
  let Y (i : ι) (ω : Ω) := w i * (X i ω - ∫ z, X i z ∂μ)
  let c (i : ι) : NNReal := ⟨w i ^ 2, sq_nonneg _⟩ * (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
  have hi : iIndepFun Y μ :=
    indep.comp (fun i x => w i * (x - ∫ z, X i z ∂μ)) (by intro i; fun_prop)
  have g : HasSubgaussianMGF (fun ω => ∑ i, Y i ω) (∑ i, c i) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hi
      (fun i _ => (hasSubgaussianMGF_of_mem_Icc (meas i) (bounds i)).const_mul (w i))
  have csum : 2 * ((∑ i, c i : NNReal) : ℝ) = (∑ i, w i ^ 2) / 2 := by
    rw [NNReal.coe_sum, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change 2 * (w i ^ 2 * (‖(1 : ℝ) - 0‖ / 2)^2) = w i ^ 2 / 2
    norm_num
    ring
  have identity : -s ^ 2 / (2 * ((∑ i, c i : NNReal) : ℝ)) = -2 * s^2 / (∑ i, w i ^ 2) := by
    rw [csum, div_div_eq_mul_div]
    ring
  let Z := fun ω => ∑ i, Y i ω
  have sub : {ω | s ≤ |Z ω|} ⊆ {ω | s ≤ Z ω} ∪ {ω | s ≤ (-Z) ω} := by
    intro ω h
    change s ≤ |Z ω| at h
    rw [abs_eq_max_neg] at h
    exact le_max_iff.mp h
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul, ← identity]
  exact add_le_add (g.measure_ge_le hs) (g.neg.measure_ge_le hs)

theorem patternTail {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin 256 → ι → Ω → ℝ) (w : ι → ℝ)
    (indep : ∀ j, iIndepFun (X j) μ) (meas : ∀ j i, AEMeasurable (X j i) μ)
    (bounds : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc 0 1)
    (p : EuclideanSpace ℝ (Fin 256)) (ph : Ω → EuclideanSpace ℝ (Fin 256))
    (mean : ∀ j, p j = ∑ i, w i * ∫ z, X j i z ∂μ)
    (emp : ∀ ω j, ph ω j = ∑ i, w i * X j i ω)
    (s : ℝ) (hs : 0 < s) :
    μ.real {ω | s ≤ dist (ph ω) p} ≤
      512 * Real.exp (-2 * s^2 / (256 * ∑ i, w i ^ 2)) := by
  let E (j : Fin 256) := {ω | s / 16 ≤ |∑ i, w i * (X j i ω - ∫ z, X j i z ∂μ)|}
  have sub : {ω | s ≤ dist (ph ω) p} ⊆ ⋃ j, E j := by
    intro ω h
    change s ≤ dist (ph ω) p at h
    by_contra bad
    have small : ∀ j, dist (ph ω j) (p j) < s / 16 := by
      intro j
      rw [Real.dist_eq, mean, emp, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      exact lt_of_not_ge fun far => bad (Set.mem_iUnion.mpr ⟨j, far⟩)
    have hd : dist (ph ω) p ^ 2 < ∑ _ : Fin 256, (s / 16) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        fun j _ => pow_lt_pow_left₀ (small j) dist_nonneg (by decide)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
    norm_num at hd
    nlinarith
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  refine (Finset.sum_le_sum (s := Finset.univ) (f := fun j => μ.real (E j))
    (g := fun _ => 2 * Real.exp (-2 * (s / 16)^2 / ∑ i, w i ^ 2))
    (fun j _ => weightedHoeffding μ (X j) w (indep j) (meas j) (bounds j) _ (by positivity))).trans_eq ?_
  have e : -2 * (s / 16)^2 / (∑ i, w i ^ 2) = -2 * s^2 / (256 * ∑ i, w i ^ 2) := by
    rw [← div_div]
    ring
  rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

theorem sitePath {α β ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (probe : List β → α) (trueAnswer : α → β) (estimate : Ω → α → β) (L : ℕ)
    (X : α → Fin 256 → ι → Ω → ℝ) (w : ι → ℝ)
    (indep : ∀ q j, iIndepFun (X q j) μ)
    (meas : ∀ q j i, AEMeasurable (X q j i) μ)
    (bounds : ∀ q j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc 0 1)
    (p : α → EuclideanSpace ℝ (Fin 256)) (ph : α → Ω → EuclideanSpace ℝ (Fin 256))
    (mean : ∀ q j, p q j = ∑ i, w i * ∫ z, X q j i z ∂μ)
    (emp : ∀ q ω j, ph q ω j = ∑ i, w i * X q j i ω)
    (f : α → β → EuclideanSpace ℝ (Fin 256) → ℝ)
    (lip : ∀ q u x y, |f q u x - f q u y| ≤ dist x y)
    (best : ∀ ω q u, f q (estimate ω q) (ph q ω) ≤ f q u (ph q ω))
    (γ : ℝ) (hg : 0 < γ)
    (gap : ∀ i < L, let q := probe (transcript probe trueAnswer i)
      ∀ u, u ≠ trueAnswer q → f q (trueAnswer q) (p q) + γ ≤ f q u (p q)) :
    μ.real {ω | transcript probe (estimate ω) L ≠ transcript probe trueAnswer L} ≤
      (512 * L : ℝ) * Real.exp (-γ^2 / (512 * ∑ i, w i ^ 2)) := by
  let η := 512 * Real.exp (-γ^2 / (512 * ∑ i, w i ^ 2))
  have localBound : ∀ i < L, let q := probe (transcript probe trueAnswer i)
      μ {ω | estimate ω q ≠ trueAnswer q} ≤ ENNReal.ofReal η := by
    intro i hi q
    have sub : {ω | estimate ω q ≠ trueAnswer q} ⊆
        {ω | γ / 2 ≤ dist (ph q ω) (p q)} := by
      intro ω bad
      change γ / 2 ≤ dist (ph q ω) (p q)
      have margin : f q (trueAnswer q) (p q) + γ ≤ f q (estimate ω q) (p q) :=
        gap i hi (estimate ω q) bad
      linarith [best ω q (trueAnswer q), (abs_le.mp (lip q (estimate ω q) (ph q ω) (p q))).1,
        (abs_le.mp (lip q (trueAnswer q) (ph q ω) (p q))).2]
    have h := patternTail μ (X q) w (indep q) (meas q) (bounds q) (p q) (ph q)
      (mean q) (emp q) (γ / 2) (by positivity)
    have eq : -2 * (γ / 2)^2 / (256 * ∑ i, w i ^ 2) = -γ^2 / (512 * ∑ i, w i ^ 2) := by
      rw [← div_div, ← div_div]
      ring
    rw [eq] at h
    exact (measure_mono sub).trans (by rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal h)
  have hh := firstError μ probe trueAnswer estimate L (ENNReal.ofReal η) localBound
  have he : 0 ≤ η := by unfold η; positivity
  have hreal := ENNReal.toReal_mono (by finiteness) hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal he] at hreal
  rw [measureReal_def]
  exact hreal.trans_eq (by unfold η; ring)

end SparseQuest
