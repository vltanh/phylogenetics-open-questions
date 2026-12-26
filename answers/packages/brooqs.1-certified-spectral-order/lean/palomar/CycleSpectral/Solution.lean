module

public import CycleSpectral

open scoped Classical

public section

namespace CycleSpectralChallenge

open CycleSpectral MeasureTheory ProbabilityTheory

theorem constant_rows {d : ℕ} (p : Parameters d) (i : Fin d) :
    ∑ j, populationF p i j = ((d-1).choose 3 : ℝ) := by
  exact CycleSpectral.constant_rows p i

theorem four_recovery (p : Parameters 4) (hp : Positive p) :
    ∃ (plane : TwoPlane (populationF p)) (δ : ℝ),
      0 < δ ∧ Separated plane δ ∧ AngularOrder (points plane) (Equiv.refl _) ∧
      ∀ i, plane.u i ^ 2 + plane.v i ^ 2 = 1/2 ∧
        plane.u i * plane.u (rotateIndex i 1) + plane.v i * plane.v (rotateIndex i 1) = 0 := by
  exact CycleSpectral.four_recovery p hp

theorem reflected_five_recovery (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    Recovers (populationF (reflectedFive a b)) (Equiv.refl _) := by
  exact CycleSpectral.reflected_five_recovery a b ha hb

theorem stable_order {d : ℕ} (hd : 4 ≤ d) (F G : Matrix (Fin d) (Fin d) ℝ)
    (hF : SymmetricConstant F) (hG : SymmetricConstant G)
    (plane : TwoPlane F) (order : Equiv.Perm (Fin d))
    (δ η e : ℝ) (hδ : 0 < δ) (hη : 0 < η) (he : 0 ≤ e)
    (hsep : Separated plane δ) (hgap : HasMargin (points plane) order η)
    (herror : CenteredError F G e) (hbound : e < δ*η/(4+η)) :
    Recovers G order := by
  exact CycleSpectral.stable_order hd F G hF hG plane order δ η e hδ hη he hsep hgap herror hbound

theorem sample_order_bound {d m : ℕ} (hd : 4 ≤ d) (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : SymmetricConstant F)
    (hmeans : ∀ k i j, (∫ ω, X k ω i j ∂μ) = F i j)
    (hrange : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ ((d-2).choose 2 : ℝ))
    (hdiag : ∀ k ω i, X k ω i i = 0)
    (hmat : ∀ k ω, SymmetricConstant (X k ω))
    (plane : TwoPlane F) (order : Equiv.Perm (Fin d)) (δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) (hsep : Separated plane δ)
    (hgap : HasMargin (points plane) order η) :
    (μ {ω | ¬Recovers (fun i j => (∑ k, X k ω i j) / (m : ℝ)) order}).toReal ≤
      HoeffdingBound d m δ η := by
  exact CycleSpectral.sample_order_bound hd hm μ X hX hi F hF hmeans hrange hdiag hmat plane order δ η hδ hη hsep hgap

theorem boundary_nineteen :
    ∃ (plane : TwoPlane (populationF (boundaryPattern 19))) (δ : ℝ),
      0 < δ ∧ Separated plane δ ∧ AngularOrder (points plane) (Equiv.refl _) ∧
      180/1000000000 < wedge (points plane 17) (points plane 18) ∧
      wedge (points plane 17) (points plane 18) < 181/1000000000 := by
  exact CycleSpectral.boundary_nineteen

theorem boundary_twenty :
    ∃ (plane : TwoPlane (populationF (boundaryPattern 20))) (δ : ℝ),
      0 < δ ∧ Separated plane δ ∧ AngularOrder (points plane) movedTwenty ∧
      ¬ AngularOrder (points plane) (Equiv.refl _) ∧
      -540/10000000000 < wedge (points plane 18) (points plane 19) ∧
      wedge (points plane 18) (points plane 19) < -539/10000000000 := by
  exact CycleSpectral.boundary_twenty

theorem binary_replay_population :
    Recovers (populationF binaryReplay) (Equiv.refl _) := by
  exact CycleSpectral.binary_replay_population

theorem symmetric {d : ℕ} (p : Parameters d) : (populationF p).IsSymm := by
  exact CycleSpectral.symmetric p

theorem four_margin (p : Parameters 4) (hp : Positive p) :
    ∃ (plane : TwoPlane (populationF p)) (δ : ℝ),
      0 < δ ∧ Separated plane δ ∧ HasMargin (points plane) (Equiv.refl _) (1/2) ∧
      ∀ i, plane.u i ^ 2 + plane.v i ^ 2 = 1/2 ∧
        plane.u i * plane.u (rotateIndex i 1) + plane.v i * plane.v (rotateIndex i 1) = 0 := by
  exact CycleSpectral.four_margin p hp

theorem five_recovery (p : Parameters 5) (hp : Positive p) :
    Recovers (populationF p) (Equiv.refl _) := by
  exact CycleSpectral.five_recovery p hp

theorem stable_centered {d : ℕ} (hd : 4 ≤ d) (F G : Matrix (Fin d) (Fin d) ℝ)
    (hG : SymmetricConstant G)
    (plane : TwoPlane F) (order : Equiv.Perm (Fin d))
    (δ η e : ℝ) (hδ : 0 < δ) (hη : 0 < η) (he : 0 ≤ e)
    (hsep : Separated plane δ) (hgap : HasMargin (points plane) order η)
    (herror : CenteredError F G e) (hbound : e < δ*η/(4+η)) :
    Recovers G order := by
  exact CycleSpectral.stable_centered hd F G hG plane order δ η e hδ hη he hsep hgap herror hbound

theorem unique_order {d : ℕ} (hd : 4 ≤ d) (F : Matrix (Fin d) (Fin d) ℝ)
    (σ τ : Equiv.Perm (Fin d)) (hs : Recovers F σ) (ht : Recovers F τ) :
    ∃ r : Fin d, (∀ i, σ i = τ (i+r)) ∨ ∀ i, σ i = τ (r-i) := by
  exact CycleSpectral.unique_order hd F σ τ hs ht

theorem nineteen_margin :
    ∃ plane : TwoPlane (populationF (boundaryPattern 19)),
      Separated plane 3 ∧ HasMargin (points plane) (Equiv.refl _) (1/100000000) ∧
      180/1000000000 < wedge (points plane 17) (points plane 18) ∧
      wedge (points plane 17) (points plane 18) < 181/1000000000 := by
  exact CycleSpectral.nineteen_margin

theorem twenty_margin :
    ∃ plane : TwoPlane (populationF (boundaryPattern 20)),
      Separated plane 3 ∧ HasMargin (points plane) movedTwenty (1/100000000) ∧
      -540/10000000000 < wedge (points plane 18) (points plane 19) ∧
      wedge (points plane 18) (points plane 19) < -539/10000000000 := by
  exact CycleSpectral.twenty_margin

theorem failure_neighborhood (G : Matrix (Fin 20) (Fin 20) ℝ)
    (hG : SymmetricConstant G)
    (herr : CenteredError (populationF (boundaryPattern 20)) G (1/200000000)) :
    Recovers G movedTwenty ∧ ¬Recovers G (Equiv.refl _) := by
  exact CycleSpectral.failure_neighborhood G hG herr

theorem twenty_success_bound {m : ℕ} (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Ω → Matrix (Fin 20) (Fin 20) ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hmeans : ∀ k i j, (∫ ω, X k ω i j ∂μ) = populationF (boundaryPattern 20) i j)
    (hrange : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ 153)
    (hdiag : ∀ k ω i, X k ω i i = 0)
    (hmat : ∀ k ω, SymmetricConstant (X k ω)) :
    (μ {ω | Recovers (fun i j => (∑ k, X k ω i j) / (m : ℝ)) (Equiv.refl _)}).toReal ≤
      HoeffdingBound 20 m 3 (1/100000000) := by
  exact CycleSpectral.twenty_success_bound hm μ X hX hi hmeans hrange hdiag hmat

theorem five_margin (p : Parameters 5) (hp : Positive p) :
    ∃ (plane : TwoPlane (populationF p)) (δ η : ℝ),
      0 < δ ∧ 0 < η ∧ Separated plane δ ∧ HasMargin (points plane) (Equiv.refl _) η := by
  exact CycleSpectral.five_margin p hp

theorem eventual_order {d : ℕ} (hd : 4 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : SymmetricConstant F)
    (hmeans : ∀ k i j, (∫ ω, X k ω i j ∂μ) = F i j)
    (hrange : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ ((d-2).choose 2 : ℝ))
    (hdiag : ∀ k ω i, X k ω i i = 0)
    (hmat : ∀ k ω, SymmetricConstant (X k ω))
    (plane : TwoPlane F) (order : Equiv.Perm (Fin d)) (δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) (hsep : Separated plane δ)
    (hgap : HasMargin (points plane) order η) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in Filter.atTop,
      Recovers (fun i j => (∑ k : Fin (n+1), X k.val ω i j) / ((n+1 : ℕ) : ℝ)) order := by
  exact CycleSpectral.eventual_order hd μ X hX hi F hF hmeans hrange hdiag hmat plane order δ η hδ hη hsep hgap

theorem small_consistency {d : ℕ} (hd : 4 ≤ d) (hle : d ≤ 5)
    (p : Parameters d) (hp : Positive p)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hmeans : ∀ k i j, (∫ ω, X k ω i j ∂μ) = populationF p i j)
    (hrange : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ ((d-2).choose 2 : ℝ))
    (hdiag : ∀ k ω i, X k ω i i = 0)
    (hmat : ∀ k ω, SymmetricConstant (X k ω))
    : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in Filter.atTop,
      Recovers (fun i j => (∑ k : Fin (n+1), X k.val ω i j) / ((n+1 : ℕ) : ℝ)) (Equiv.refl _) := by
  exact CycleSpectral.small_consistency hd hle p hp μ X hX hi hmeans hrange hdiag hmat

theorem twenty_persistent_failure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Matrix (Fin 20) (Fin 20) ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hmeans : ∀ k i j, (∫ ω, X k ω i j ∂μ) = populationF (boundaryPattern 20) i j)
    (hrange : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ 153)
    (hdiag : ∀ k ω i, X k ω i i = 0)
    (hmat : ∀ k ω, SymmetricConstant (X k ω))
    : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in Filter.atTop,
      Recovers (fun i j => (∑ k : Fin (n+1), X k.val ω i j) / ((n+1 : ℕ) : ℝ)) movedTwenty ∧
      ¬Recovers (fun i j => (∑ k : Fin (n+1), X k.val ω i j) / ((n+1 : ℕ) : ℝ)) (Equiv.refl _) := by
  exact CycleSpectral.twenty_persistent_failure μ X hX hi hmeans hrange hdiag hmat

end CycleSpectralChallenge
