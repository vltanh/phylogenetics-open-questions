import NonbinaryME.Quartet
import NonbinaryME.BinaryDefs

namespace NonbinaryME

open scoped BigOperators

theorem binaryDen_pos (v : Pair → ℝ) (hv : ∀ p, 0 < v p) (s : Split) :
    0 < binaryDen v s := by
  have h0 := oppositeVar_pos v hv 0
  have h1 := oppositeVar_pos v hv 1
  have h2 := oppositeVar_pos v hv 2
  fin_cases s <;> simp [binaryDen] <;> positivity

theorem binary_injective (s : Split) : Function.Injective (predict (binaryMatrix s)) := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  fin_cases s <;>
    simp [predict, binaryMatrix, starMatrix, leftEnd, rightEnd, cutVector,
      Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
  all_goals
    funext e
    fin_cases e <;> dsimp <;> linarith

theorem binaryReconstruct_prediction (s : Split) (q : Pair → ℝ)
    (hq : BinaryRelation s q) :
    predict (binaryMatrix s) (binaryReconstruct s q) = q := by
  fin_cases s <;> simp [BinaryRelation, oppositeSum] at hq
  all_goals
    funext p
    fin_cases p <;>
      simp [predict, binaryMatrix, binaryReconstruct, starMatrix,
        leftEnd, rightEnd, cutVector, Fin.sum_univ_succ] <;> linarith

theorem binaryProjected_relation (v d : Pair → ℝ) (hv : ∀ p, 0 < v p)
    (s : Split) : BinaryRelation s (binaryProjected v d s) := by
  have h0 := ne_of_gt (binaryDen_pos v hv 0)
  have h1 := ne_of_gt (binaryDen_pos v hv 1)
  have h2 := ne_of_gt (binaryDen_pos v hv 2)
  fin_cases s <;>
    simp [BinaryRelation, oppositeSum, binaryProjected, binaryFlux, pairClass]
  all_goals
    field_simp [h0, h1, h2] <;> simp [binaryDen, oppositeVar] <;> ring

theorem fitBinary_prediction (v d : Pair → ℝ) (hv : ∀ p, 0 < v p)
    (s : Split) :
    predict (binaryMatrix s) (fitBinary v d s) = binaryProjected v d s := by
  exact binaryReconstruct_prediction s _ (binaryProjected_relation v d hv s)

theorem fitBinary_normal (v d : Pair → ℝ) (hv : ∀ p, 0 < v p)
    (s : Split) :
    Normal (fun p => (v p)⁻¹) d (binaryMatrix s) (fitBinary v d s) := by
  have hp := fitBinary_prediction v d hv s
  have hc (p : Pair) : (v p)⁻¹ * (d p - binaryProjected v d s p) =
      binaryFlux v d s (pairClass p) := by
    unfold binaryProjected
    field_simp [ne_of_gt (hv p)] <;> ring
  intro e
  simp_rw [hp, hc]
  fin_cases s <;> fin_cases e <;>
    simp [binaryMatrix, starMatrix, leftEnd, rightEnd, cutVector,
      pairClass, binaryFlux, Fin.sum_univ_succ] <;> ring

/-- The binary formulas are unique minimizers of the actual weighted loss. -/
theorem fitBinary_spec (v d : Pair → ℝ) (hv : ∀ p, 0 < v p) (s : Split) :
    Minimizes (fun p => (v p)⁻¹) d (binaryMatrix s) (fitBinary v d s) ∧
    ∀ y, loss (fun p => (v p)⁻¹) d (binaryMatrix s) y =
      loss (fun p => (v p)⁻¹) d (binaryMatrix s) (fitBinary v d s) →
      y = fitBinary v d s := by
  have hn := fitBinary_normal v d hv s
  exact ⟨normal_minimizes _ _ _ _ (fun p => (inv_pos.mpr (hv p)).le) hn,
    normal_unique _ _ _ _ (fun p => inv_pos.mpr (hv p)) hn (binary_injective s)⟩

theorem fitBinary_total (v d : Pair → ℝ) (hv : ∀ p, 0 < v p)
    (s : Split) : total (fitBinary v d s) = binaryScore v d s := by
  have h0 := ne_of_gt (binaryDen_pos v hv 0)
  have h1 := ne_of_gt (binaryDen_pos v hv 1)
  have h2 := ne_of_gt (binaryDen_pos v hv 2)
  fin_cases s <;>
    simp [total, fitBinary, binaryReconstruct, binaryProjected, binaryFlux,
      binaryScore, oppositeSum, pairClass, Fin.sum_univ_succ]
  all_goals
    field_simp [h0, h1, h2] <;> simp [binaryDen, oppositeVar] <;> ring

/-- Every wrong binary quartet has strictly larger fitted total length. -/
theorem binary_quartet_gap (v : Pair → ℝ) (hv : ∀ p, 0 < v p)
    (b : Leaf → ℝ) (h : ℝ) (trueSplit candidate : Split) :
    total (fitBinary v (quartet b h trueSplit) candidate) - (total b + h) =
      if candidate = trueSplit then 0
      else h * oppositeVar v trueSplit / binaryDen v candidate := by
  rw [fitBinary_total v _ hv]
  have h0 := ne_of_gt (binaryDen_pos v hv 0)
  have h1 := ne_of_gt (binaryDen_pos v hv 1)
  have h2 := ne_of_gt (binaryDen_pos v hv 2)
  fin_cases trueSplit <;> fin_cases candidate <;>
    simp [binaryScore, quartet, predict, starMatrix, leftEnd, rightEnd,
      cutVector, oppositeSum, total, Fin.sum_univ_succ]
  all_goals
    field_simp [h0, h1, h2] <;> simp [binaryDen] <;> ring

theorem binary_true_total (v : Pair → ℝ) (hv : ∀ p, 0 < v p)
    (b : Leaf → ℝ) (h : ℝ) (s : Split) :
    total (fitBinary v (quartet b h s) s) = total b + h := by
  have hg := binary_quartet_gap v hv b h s s
  simpa using sub_eq_zero.mp (by simpa using hg)

theorem wrong_binary_strict (v : Pair → ℝ) (hv : ∀ p, 0 < v p)
    (b : Leaf → ℝ) (h : ℝ) (hh : 0 < h) (t s : Split) (hst : s ≠ t) :
    total b + h < total (fitBinary v (quartet b h t) s) := by
  have hg := binary_quartet_gap v hv b h t s
  rw [if_neg hst] at hg
  have hp : 0 < h * oppositeVar v t / binaryDen v s :=
    div_pos (mul_pos hh (oppositeVar_pos v hv t)) (binaryDen_pos v hv s)
  linarith

/-- The quartet classification includes all three binary candidates and the star. -/
theorem full_quartet_classification (v : Pair → ℝ) (hv : ∀ p, 0 < v p)
    (b : Leaf → ℝ) (h : ℝ) (hh : 0 < h) (t : Split) :
    total (fitBinary v (quartet b h t) t) = total b + h ∧
    (∀ s, s ≠ t → total b + h < total (fitBinary v (quartet b h t) s)) ∧
    (total (fitStar v (quartet b h t)) < total b + h ↔
      starGapNumerator v t < 0) := by
  exact ⟨binary_true_total v hv b h t,
    fun s hs => wrong_binary_strict v hv b h hh t s hs,
    star_undercuts_iff v hv b h hh t⟩

/-- For the rational witness the entire comparison is one quartet contrast. -/
theorem witness_score_identity (d : Pair → ℝ) :
    total (fitStar (objectVariance (familyWeights 4)) d) -
      total (fitBinary (objectVariance (familyWeights 4)) d 2) =
        quartetContrast d / 132 := by
  have hv := objectVariance_pos (familyWeights 4) (familyWeights_pos 4 (by norm_num))
  rw [fitStar_total _ _ hv, fitBinary_total _ _ hv]
  norm_num [starScore, binaryScore, starDen, binaryDen, oppositeVar,
    oppositeSum, objectVariance, familyWeights, leftEnd, rightEnd,
    quartetContrast] <;> ring

/-- A sharp, nonasymptotic open score-order neighborhood of the counterexample. -/
theorem witness_score_robust (b : Leaf → ℝ) (h eps : ℝ)
    (hh : 0 < h) (heps : 0 ≤ eps) (hsmall : eps < h / 2)
    (e : Pair → ℝ) (he : ∀ p, |e p| ≤ eps) :
    total (fitStar (objectVariance (familyWeights 4))
      (fun p => quartet b h 2 p + e p)) <
    total (fitBinary (objectVariance (familyWeights 4))
      (fun p => quartet b h 2 p + e p) 2) := by
  obtain ⟨he0lo, he0hi⟩ := abs_le.mp (he 0)
  obtain ⟨he1lo, he1hi⟩ := abs_le.mp (he 1)
  obtain ⟨he2lo, he2hi⟩ := abs_le.mp (he 2)
  obtain ⟨he3lo, he3hi⟩ := abs_le.mp (he 3)
  obtain ⟨he4lo, he4hi⟩ := abs_le.mp (he 4)
  obtain ⟨he5lo, he5hi⟩ := abs_le.mp (he 5)
  have hc : quartetContrast (fun p => quartet b h 2 p + e p) < 0 := by
    simp [quartetContrast, quartet, predict, starMatrix, leftEnd, rightEnd,
      cutVector, Fin.sum_univ_succ]
    linarith
  have hg := witness_score_identity (fun p => quartet b h 2 p + e p)
  have hn : quartetContrast (fun p => quartet b h 2 p + e p) / 132 < 0 :=
    div_neg_of_neg_of_pos hc (by norm_num)
  linarith

/-- The open score-order radius h/2 is attained at equality. -/
theorem witness_score_boundary (b : Leaf → ℝ) (h : ℝ) :
    let e : Pair → ℝ := ![-h/2, -h/2, h/2, h/2, -h/2, -h/2]
    total (fitStar (objectVariance (familyWeights 4))
      (fun p => quartet b h 2 p + e p)) =
    total (fitBinary (objectVariance (familyWeights 4))
      (fun p => quartet b h 2 p + e p) 2) := by
  dsimp
  have hg := witness_score_identity
    (fun p => quartet b h 2 p +
      (![-h/2, -h/2, h/2, h/2, -h/2, -h/2] : Pair → ℝ) p)
  have hc : quartetContrast (fun p => quartet b h 2 p +
      (![-h/2, -h/2, h/2, h/2, -h/2, -h/2] : Pair → ℝ) p) = 0 := by
    simp [quartetContrast, quartet, predict, starMatrix, leftEnd, rightEnd,
      cutVector, Fin.sum_univ_succ] <;> ring
  rw [hc, zero_div] at hg
  linarith

end NonbinaryME
