import FlowBounds.Geometry

noncomputable section
open scoped BigOperators
open Finset

namespace FlowBounds

theorem scaled_capacity {a A r : ℝ} (ha : 0 < a) (h : A ^ 2 * r ≤ a ^ 2) :
    (A / a) ^ 2 * r ≤ 1 := by
  have he : a ^ 2 * ((A / a) ^ 2 * r) = A ^ 2 * r := by
    field_simp [ne_of_gt ha]
    <;> ring
  have hp : 0 < a ^ 2 := sq_pos_of_pos ha
  nlinarith

section Construction
variable {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
variable {C : Axis K I J → Axis K I J → Prop}
variable {a A : I → ℝ} {b B : J → ℝ}

def fromFlow (q : FlowCertificate C a b A B)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) : CoefficientCertificate C where
  alpha i j := Real.sqrt (q.q i j) * (A i / a i)
  beta i j := Real.sqrt (q.q i j) * (B j / b j)
  mu i := Real.sqrt (1 - (A i / a i) ^ 2 * rowSum q.q i)
  nu j := Real.sqrt (1 - (B j / b j) ^ 2 * colSum q.q j)
  left_budget i := by
    have hcap := scaled_capacity (ha i) (q.row_capacity i)
    have hsum :
        (∑ j, (Real.sqrt (q.q i j) * (A i / a i)) ^ 2) =
          (A i / a i) ^ 2 * rowSum q.q i := by
      calc
        _ = ∑ j, q.q i j * (A i / a i) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_pow, Real.sq_sqrt (q.nonneg i j)]
        _ = _ := by rw [← Finset.sum_mul]; unfold rowSum; ring
    rw [hsum, Real.sq_sqrt (sub_nonneg.mpr hcap)]
    ring
  right_budget j := by
    have hcap := scaled_capacity (hb j) (q.col_capacity j)
    have hsum :
        (∑ i, (Real.sqrt (q.q i j) * (B j / b j)) ^ 2) =
          (B j / b j) ^ 2 * colSum q.q j := by
      calc
        _ = ∑ i, q.q i j * (B j / b j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_pow, Real.sq_sqrt (q.nonneg i j)]
        _ = _ := by rw [← Finset.sum_mul]; unfold colSum; ring
    rw [hsum, Real.sq_sqrt (sub_nonneg.mpr hcap)]
    ring
  support i j hc := by simp [q.support i j hc]

theorem fromFlow_product (q : FlowCertificate C a b A B)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (i : I) (j : J) :
    (fromFlow q ha hb).alpha i j * (fromFlow q ha hb).beta i j * a i * b j =
      q.q i j * A i * B j := by
  change (Real.sqrt (q.q i j) * (A i / a i)) *
      (Real.sqrt (q.q i j) * (B j / b j)) * a i * b j = _
  calc
    _ = (Real.sqrt (q.q i j)) ^ 2 * A i * B j := by
      field_simp [ne_of_gt (ha i), ne_of_gt (hb j)]
      <;> ring
    _ = _ := by rw [Real.sq_sqrt (q.nonneg i j)]

theorem endpoint_baseline (c d : K → ℝ) :
    l2 (start (J := J) c a - finish (I := I) d b) ^ 2 = baseline c d a b := by
  rw [l2_sq]
  simp only [Fintype.sum_sum_type, Pi.sub_apply, start, finish, sub_zero, zero_sub, neg_sq]
  unfold baseline
  ring

theorem flow_endpoint_sq (q : FlowCertificate C a b A B)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (c d : K → ℝ) :
    l2 (lift (fromFlow q ha hb) (start c a) -
      lift (fromFlow q ha hb) (finish d b)) ^ 2 =
        baseline c d a b + 2 * correction q.q A B := by
  rw [← lift_sub, lift_sq, endpoint_baseline]
  have ht (i : I) (j : J) :
      (fromFlow q ha hb).alpha i j * (fromFlow q ha hb).beta i j *
        (start (J := J) c a - finish (I := I) d b) (.inr (.inl i)) *
        (start (J := J) c a - finish (I := I) d b) (.inr (.inr j)) = -(q.q i j * A i * B j) := by
    simp only [Pi.sub_apply, start, finish, sub_zero, zero_sub]
    have h := fromFlow_product q ha hb i j
    nlinarith
  simp_rw [ht]
  simp only [Finset.sum_neg_distrib]
  unfold correction
  ring

/-- Main certificate theorem: the lower bound is derived from the flow and the
orthant metric itself, rather than assumed as a certificate field. -/
theorem flow_lower_bound (q : FlowCertificate C a b A B)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (c d : K → ℝ)
    (hx : Admissible C (start (J := J) c a))
    (hy : Admissible C (finish (I := I) d b)) :
    baseline c d a b + 2 * correction q.q A B ≤
      intrinsicDistance C (start c a) (finish d b) ^ 2 := by
  have h := lift_intrinsic_lower (fromFlow q ha hb) hx hy
  have hs := (sq_le_sq₀ (l2_nonneg _) (intrinsic_nonneg hx hy)).2 h
  rw [flow_endpoint_sq q ha hb c d] at hs
  exact hs

end Construction

theorem correction_nonneg {I J : Type*} [Fintype I] [Fintype J]
    {q : I → J → ℝ} {A : I → ℝ} {B : J → ℝ}
    (hq : ∀ i j, 0 ≤ q i j) (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j) :
    0 ≤ correction q A B := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (hq i j) (hA i)) (hB j)

theorem correction_monotone {I J : Type*} [Fintype I] [Fintype J]
    {q r : I → J → ℝ} {A : I → ℝ} {B : J → ℝ}
    (h : ∀ i j, q i j ≤ r i j) (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j) :
    correction q A B ≤ correction r A B := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h i j) (hA i)) (hB j)

theorem constant_correction {I J : Type*} [Fintype I] [Fintype J]
    (q : I → J → ℝ) (A B : ℝ) :
    correction q (fun _ => A) (fun _ => B) = A * B * flowValue q := by
  unfold correction flowValue
  simp only [← Finset.sum_mul]
  ring

theorem flow_value_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (q : I → J → ℝ) (hq : ∀ i j, 0 ≤ q i j) : 0 ≤ flowValue q := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hq i j))

theorem normalized_value_le_one {I J : Type*} [Fintype I] [Fintype J]
    (q : I → J → ℝ) (a : I → ℝ) (A : ℝ) (hA : 0 < A)
    (hnorm : ∑ i, a i ^ 2 = A ^ 2)
    (hcap : ∀ i, A ^ 2 * rowSum q i ≤ a i ^ 2) : flowValue q ≤ 1 := by
  have hsum : (∑ i, A ^ 2 * rowSum q i) ≤ ∑ i, a i ^ 2 :=
    Finset.sum_le_sum (fun i _ => hcap i)
  rw [hnorm] at hsum
  have hrewrite : (∑ i, A ^ 2 * rowSum q i) = A ^ 2 * flowValue q := by
    simp only [rowSum, flowValue, Finset.mul_sum]
  rw [hrewrite] at hsum
  have hp := sq_pos_of_pos hA
  nlinarith

end FlowBounds
