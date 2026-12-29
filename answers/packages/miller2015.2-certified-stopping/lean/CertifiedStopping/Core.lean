import CertifiedStopping.Defs

namespace CertifiedStopping
open scoped BigOperators

/-- The finite normalized weights really are the weights of the merge computation. -/
theorem coefficient_nonneg {I : Type*} [DecidableEq I] (B : Blend I) (i : I) :
    0 ≤ coefficient B i := by
  induction B with
  | leaf j => by_cases h : j = i <;> simp [coefficient, h]
  | node t l r hl hr =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hl)
      (mul_nonneg t.property.1 hr)

theorem coefficient_total {I : Type*} [Fintype I] [DecidableEq I] (B : Blend I) :
    ∑ i, coefficient B i = 1 := by
  induction B with
  | leaf j => simp [coefficient, eq_comm]
  | node t l r hl hr =>
    simp only [coefficient, Finset.sum_add_distrib, ← Finset.mul_sum, hl, hr]
    ring

theorem blend_is_law {X I : Type*} [Fintype I] [DecidableEq I]
    (p : I → X) (B : Blend I) : IsLaw (blendLaw p B) :=
  ⟨coefficient_nonneg B, coefficient_total B⟩

theorem risk_node {X I : Type*} [Fintype I] [DecidableEq I]
    (d : X → X → ℝ) (p : I → X) (t : UnitWeight) (l r : Blend I) (z : X) :
    risk d (blendLaw p (.node t l r)) z =
      (1 - t.val) * risk d (blendLaw p l) z + t.val * risk d (blendLaw p r) z := by
  simp [risk, blendLaw, coefficient, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

/-- The scalar credit is a lower quadratic model of the actual finite empirical objective. -/
theorem blend_minorant {X I : Type*} [Fintype I] [DecidableEq I]
    (G : Geometry X) (p : I → X) (B : Blend I) (z : X) :
    G.dist (center G p B) z ^ 2 + credit G p B ≤ risk G.dist (blendLaw p B) z := by
  induction B with
  | leaf i =>
    simp [center, credit, risk, blendLaw, coefficient, G.symm (p i) z]
  | node t l r hl hr =>
    rw [risk_node]
    simp only [center, credit]
    have hc := G.convexSq (center G p l) (center G p r) z t.val
      t.property.1 t.property.2
    have hl' := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr t.property.2)
    have hr' := mul_le_mul_of_nonneg_left hr t.property.1
    linarith

theorem gap_nonneg {X I : Type*} [Fintype I] [DecidableEq I]
    (G : Geometry X) (p : I → X) (B : Blend I) : 0 ≤ gap G p B := by
  have h := blend_minorant G p B (center G p B)
  simpa [gap, G.self] using sub_nonneg.mpr h

theorem weighted_affine_sum {I : Type*} [Fintype I]
    (w f g : I → ℝ) (s t c : ℝ) :
    (∑ i, w i * (s * f i + t * g i - c)) =
      s * (∑ i, w i * f i) + t * (∑ i, w i * g i) - c * (∑ i, w i) := by
  calc
    _ = ∑ i, (s * (w i * f i) + t * (w i * g i) - c * w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem risk_convex_sq {X I : Type*} [Fintype I]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (b x : X) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    risk G.dist P (G.mix b x t) ≤
      (1 - t) * risk G.dist P b + t * risk G.dist P x -
        t * (1 - t) * G.dist b x ^ 2 := by
  calc
    _ ≤ ∑ i, P.weight i * ((1 - t) * G.dist b (P.point i) ^ 2 +
        t * G.dist x (P.point i) ^ 2 - t * (1 - t) * G.dist b x ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (G.convexSq b x (P.point i) t ht0 ht1) (hP.1 i)
    _ = _ := by rw [weighted_affine_sum, hP.2]; simp [risk]

/-- Derives the classical variance inequality from minimization and CAT convexity. -/
theorem mean_variance {X I : Type*} [Fintype I]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (b : X)
    (hb : IsMean G.dist P b) (x : X) :
    G.dist x b ^ 2 ≤ risk G.dist P x - risk G.dist P b := by
  rw [G.symm x b]
  let v := G.dist b x ^ 2
  let e := risk G.dist P x - risk G.dist P b
  have he : 0 ≤ e := sub_nonneg.mpr (hb x)
  change v ≤ e
  by_contra h
  have hev : e < v := lt_of_not_ge h
  have hv : 0 < v := lt_of_le_of_lt he hev
  let t := (v - e) / (2 * v)
  have ht : 0 < t := div_pos (sub_pos.mpr hev) (by positivity)
  have ht1 : t ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2 * v)).2
    linarith
  have htEq : t * (2 * v) = v - e := by
    dsimp [t]
    field_simp [ne_of_gt hv]
  have hc := risk_convex_sq G P hP b x t ht.le ht1
  have hm := hb (G.mix b x t)
  have hbad : t * (v - e - t * v) ≤ 0 := by
    dsimp [v, e] at *
    nlinarith
  have hpositive : 0 < v - e - t * v := by nlinarith
  have := mul_pos ht hpositive
  linarith

theorem coupling_left {X I J : Type*} [Fintype I] [Fintype J]
    (P : Law X I) (Q : Law X J) (π : I → J → ℝ) (hπ : IsCoupling P Q π)
    (f : I → ℝ) : (∑ i, ∑ j, π i j * f i) = ∑ i, P.weight i * f i := by
  simp_rw [← Finset.sum_mul, hπ.2.1]

theorem coupling_right {X I J : Type*} [Fintype I] [Fintype J]
    (P : Law X I) (Q : Law X J) (π : I → J → ℝ) (hπ : IsCoupling P Q π)
    (f : J → ℝ) : (∑ i, ∑ j, π i j * f j) = ∑ j, Q.weight j * f j := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hπ.2.2]

theorem coupling_difference {X I J : Type*} [Fintype I] [Fintype J]
    (P : Law X I) (Q : Law X J) (π : I → J → ℝ) (hπ : IsCoupling P Q π)
    (f : I → ℝ) (g : J → ℝ) :
    (∑ i, ∑ j, π i j * (g j - f i)) =
      (∑ j, Q.weight j * g j) - (∑ i, P.weight i * f i) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [coupling_right P Q π hπ g, coupling_left P Q π hπ f]

theorem transport_nonneg {X I J : Type*} [Fintype I] [Fintype J]
    (G : Geometry X) (P : Law X I) (Q : Law X J)
    (π : I → J → ℝ) (hπ : IsCoupling P Q π) :
    0 ≤ transportCost G.dist P Q π := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (hπ.1 i j) (G.nonneg _ _)

/-- A concrete coupling transports loss contrasts, without assuming a mean of Q. -/
theorem coupled_contrast {X I J : Type*} [Fintype I] [Fintype J]
    (G : Geometry X) (P : Law X I) (Q : Law X J)
    (π : I → J → ℝ) (hπ : IsCoupling P Q π) (x b : X) :
    risk G.dist Q b - risk G.dist Q x - risk G.dist P b + risk G.dist P x ≤
      2 * G.dist x b * transportCost G.dist P Q π := by
  calc
    _ = ∑ i, ∑ j, π i j * ((G.dist b (Q.point j) ^ 2 - G.dist x (Q.point j) ^ 2) -
        (G.dist b (P.point i) ^ 2 - G.dist x (P.point i) ^ 2)) := by
      rw [coupling_difference P Q π hπ]
      simp only [risk, mul_sub, Finset.sum_sub_distrib]
      ring
    _ ≤ ∑ i, ∑ j, (2 * G.dist x b) * (π i j * G.dist (P.point i) (Q.point j)) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h := mul_le_mul_of_nonneg_left (G.fourPoint x b (P.point i) (Q.point j))
        (hπ.1 i j)
      convert h using 1 <;> ring
    _ = _ := by simp [transportCost, Finset.mul_sum, mul_assoc]

/-- Finite Kantorovich weak duality; used to certify exact transport in the sharp example. -/
theorem coupling_potential_lower {X I J : Type*} [Fintype I] [Fintype J]
    (d : X → X → ℝ) (P : Law X I) (Q : Law X J) (π : I → J → ℝ)
    (hπ : IsCoupling P Q π) (f : X → ℝ)
    (hf : ∀ i j, f (Q.point j) - f (P.point i) ≤ d (P.point i) (Q.point j)) :
    (∑ j, Q.weight j * f (Q.point j)) - (∑ i, P.weight i * f (P.point i)) ≤
      transportCost d P Q π := by
  rw [← coupling_difference P Q π hπ (fun i => f (P.point i)) (fun j => f (Q.point j))]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hf i j) (hπ.1 i j)

/-- The essential joint inequality; the factor two uses both lower quadratic models. -/
theorem certificate_quadratic {X I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (p : J → X) (B : Blend J)
    (π : I → J → ℝ) (hπ : IsCoupling P (blendLaw p B) π)
    (b : X) (hb : IsMean G.dist P b) :
    2 * G.dist (center G p B) b ^ 2 ≤ gap G p B +
      2 * G.dist (center G p B) b * transportCost G.dist P (blendLaw p B) π := by
  have hm := blend_minorant G p B b
  have hv := mean_variance G P hP b hb (center G p B)
  have ht := coupled_contrast G P (blendLaw p B) π hπ (center G p B) b
  dsimp [gap]
  linarith

end CertifiedStopping
