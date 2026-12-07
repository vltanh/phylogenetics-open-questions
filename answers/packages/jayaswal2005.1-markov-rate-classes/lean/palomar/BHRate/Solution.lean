module

public import BHRate.Defs

public section

open scoped BigOperators Matrix

namespace BHRate

private theorem positive_flip {q : ℕ} {e : Edge q} (he : e.IsPositive) :
    e.flip.IsPositive := by
  refine ⟨fun a b => he.1 b a, he.2.2.1, he.2.1, he.2.2.2.2.1, he.2.2.2.1, ?_⟩
  change (∑ b, e.right b) = 1
  simp_rw [← he.2.2.2.2.1]
  rw [Finset.sum_comm]
  simpa only [he.2.2.2.1] using he.2.2.2.2.2

private theorem forward_row_sum {q : ℕ} {e : Edge q} (he : e.IsPositive) (a : State q) :
    (∑ b, e.forward a b) = 1 := by
  unfold Edge.forward
  rw [← Finset.sum_div, he.2.2.2.1, div_self (he.2.1 a).ne']

private theorem forward_push {q : ℕ} {e : Edge q} (he : e.IsPositive) :
    e.left ᵥ* e.forward = e.right := by
  funext b
  unfold Matrix.vecMul dotProduct
  calc
    (∑ a, e.left a * e.forward a b) = ∑ a, e.joint a b := by
      apply Finset.sum_congr rfl
      intro a _
      dsimp [Edge.forward]
      field_simp [(he.2.1 a).ne']
    _ = e.right b := he.2.2.2.2.1 b

private theorem forward_joint {q : ℕ} {e : Edge q} (he : e.IsPositive) :
    Matrix.diagonal e.left * e.forward = e.joint := by
  ext a b
  rw [Matrix.diagonal_mul]
  unfold Edge.forward
  field_simp [(he.2.1 a).ne']

theorem effectiveJoint_zero {q : ℕ} (e : Edge q) (he : e.IsPositive) :
    e.effectiveJoint 0 = e.joint := by
  simpa [Edge.effectiveJoint, Edge.effective] using forward_joint he

private theorem mulVec_ones {q : ℕ} {e : Edge q} (he : e.IsPositive) :
    e.forward *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext a
  simpa [Matrix.mulVec, dotProduct] using forward_row_sum he a

private theorem transpose_forward {q : ℕ} (e : Edge q) (he : e.IsPositive) :
    e.forward.transpose * Matrix.diagonal e.left = Matrix.diagonal e.right * e.reverse := by
  rw [← Matrix.diagonal_transpose, ← Matrix.transpose_mul, forward_joint he]
  exact (forward_joint (positive_flip he)).symm

private theorem transpose_reverse {q : ℕ} (e : Edge q) (he : e.IsPositive) :
    e.reverse.transpose * Matrix.diagonal e.right = Matrix.diagonal e.left * e.forward :=
  transpose_forward e.flip (positive_flip he)

private theorem pow_left_push {q : ℕ} (e : Edge q) (he : e.IsPositive) (r : ℕ) :
    e.left ᵥ* (e.forward * e.reverse) ^ r = e.left := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, ← Matrix.vecMul_vecMul, forward_push he]
    exact forward_push (positive_flip he)

private theorem pow_ones {q : ℕ} (e : Edge q) (he : e.IsPositive) (r : ℕ) :
    (e.forward * e.reverse) ^ r *ᵥ (fun _ => 1) = fun _ => 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [show e.reverse *ᵥ (fun _ => 1) = (fun _ => 1) from mulVec_ones (positive_flip he),
      mulVec_ones he, ih]

private theorem effective_transpose {q : ℕ} (e : Edge q) (he : e.IsPositive) (r : ℕ) :
    e.flip.effectiveJoint r = (e.effectiveJoint r).transpose := by
  have symAssist : (e.forward * e.reverse).transpose * Matrix.diagonal e.left =
      Matrix.diagonal e.left * (e.forward * e.reverse) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, transpose_forward e he,
      ← Matrix.mul_assoc, transpose_reverse e he, Matrix.mul_assoc]
  have powAssist : ((e.forward * e.reverse) ^ r).transpose * Matrix.diagonal e.left =
      Matrix.diagonal e.left * (e.forward * e.reverse) ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', Matrix.transpose_mul, Matrix.mul_assoc, symAssist,
        ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ, pow_succ']
  symm
  unfold Edge.effectiveJoint Edge.effective
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.mul_assoc, powAssist, ← Matrix.mul_assoc, transpose_forward e he,
    Matrix.mul_assoc, ← Matrix.mul_pow_mul e.reverse e.forward r]
  rfl

theorem effectiveMarginals_and_reverse {q : ℕ} (e : Edge q)
    (he : e.IsPositive) (r : ℕ) :
    (∀ a, ∑ b, e.effectiveJoint r a b = e.left a) ∧
    (∀ b, ∑ a, e.effectiveJoint r a b = e.right b) ∧
    e.flip.effectiveJoint r = (e.effectiveJoint r).transpose := by
  constructor
  · intro a
    have row : (∑ b, e.effective r a b) = 1 := by
      have aux : e.effective r *ᵥ (fun _ => 1) = fun _ => 1 := by
        unfold Edge.effective
        rw [← Matrix.mulVec_mulVec, mulVec_ones he, pow_ones e he]
      simpa [Matrix.mulVec, dotProduct] using congrFun aux a
    simp only [Edge.effectiveJoint, Matrix.diagonal_mul]
    rw [← Finset.mul_sum, row, mul_one]
  · constructor
    · intro b
      have push : e.left ᵥ* e.effective r = e.right := by
        unfold Edge.effective
        rw [← Matrix.vecMul_vecMul, pow_left_push e he, forward_push he]
      simpa [Edge.effectiveJoint, Matrix.diagonal_mul, Matrix.vecMul, dotProduct] using
        congrFun push b
    · exact effective_transpose e he r

private theorem standardized_diag {q : ℕ} (e : Edge q) (he : e.IsPositive) (mat : Table q) :
    e.standardized (Matrix.diagonal e.left * mat) =
      Matrix.diagonal (fun a => Real.sqrt (e.left a)) * mat *
        Matrix.diagonal (fun b => (Real.sqrt (e.right b))⁻¹) := by
  ext a b
  have la := he.2.1 a
  have rb := he.2.2.1 b
  simp only [Edge.standardized, Matrix.diagonal_mul, Matrix.mul_diagonal]
  field_simp [Real.sqrt_ne_zero'.mpr la, Real.sqrt_ne_zero'.mpr rb]
  rw [Real.sq_sqrt la.le, mul_comm]

private theorem standardized_flip {q : ℕ} (e : Edge q) :
    e.flip.standardized e.flip.joint = (e.standardized e.joint).transpose := by
  ext a b
  simp only [Edge.flip, Edge.standardized, Matrix.transpose_apply]
  rw [mul_comm]

private theorem sqrt_diag_inverse {q : ℕ} (v : State q → ℝ) (pos : ∀ a, 0 < v a) :
    Matrix.diagonal (fun a => (Real.sqrt (v a))⁻¹) * Matrix.diagonal (fun a => Real.sqrt (v a)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  have pointwise : (fun a => (Real.sqrt (v a))⁻¹ * Real.sqrt (v a)) = fun _ => 1 := by
    funext a
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (pos a))
  rw [pointwise, Matrix.diagonal_one]

private theorem conjugated_pow {q : ℕ} (A IA B : Table q) (cancel : IA * A = 1) (r : ℕ)
    (cancelOther : A * IA = 1) :
    (A * B * IA) ^ r = A * B ^ r * IA := by
  induction r with
  | zero => simp [cancelOther]
  | succ r ih =>
    calc
      (A * B * IA) ^ (r + 1) = (A * B ^ r * IA) * (A * B * IA) := by rw [pow_succ, ih]
      _ = A * (B ^ r * (IA * A) * B) * IA := by noncomm_ring
      _ = A * B ^ (r + 1) * IA := by rw [cancel, mul_one, pow_succ]

/-- Standardized joint tables follow the odd singular-power matrix identity. -/
theorem standardized_odd_power {q : ℕ} (e : Edge q) (he : e.IsPositive) (r : ℕ) :
    e.standardized (e.effectiveJoint r) =
      (e.standardized e.joint * (e.standardized e.joint).transpose)^r *
        e.standardized e.joint := by
  let A := Matrix.diagonal (fun a => Real.sqrt (e.left a))
  let IA := Matrix.diagonal (fun a => (Real.sqrt (e.left a))⁻¹)
  let B := Matrix.diagonal (fun b => Real.sqrt (e.right b))
  let IB := Matrix.diagonal (fun b => (Real.sqrt (e.right b))⁻¹)
  have AB : IA * A = 1 := sqrt_diag_inverse e.left he.2.1
  have BA : A * IA = 1 := by
    rw [show A * IA = IA * A by
      unfold A IA
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext a
      exact mul_comm _ _, AB]
  have cancelB : IB * B = 1 := sqrt_diag_inverse e.right he.2.2.1
  have forward : e.standardized e.joint = A * e.forward * IB := by
    rw [← forward_joint he]
    exact standardized_diag e he e.forward
  have reverse : (e.standardized e.joint).transpose = B * e.reverse * IA := by
    rw [← standardized_flip, ← forward_joint (positive_flip he)]
    exact standardized_diag e.flip (positive_flip he) e.reverse
  have product : (A * e.forward * IB) * (B * e.reverse * IA) =
      A * (e.forward * e.reverse) * IA := by
    calc
      _ = A * (e.forward * (IB * B) * e.reverse) * IA := by noncomm_ring
      _ = _ := by rw [cancelB, mul_one]
  rw [reverse, forward, product, conjugated_pow _ _ _ AB r BA]
  unfold Edge.effectiveJoint
  rw [standardized_diag e he]
  change A * ((e.forward * e.reverse) ^ r * e.forward) * IB =
    (A * (e.forward * e.reverse) ^ r * IA) * (A * e.forward * IB)
  calc
    _ = A * ((e.forward * e.reverse) ^ r * (IA * A) * e.forward) * IB := by rw [AB, mul_one]
    _ = _ := by noncomm_ring

theorem microstep_adjoint_entry {q : ℕ} (pre step post xi : Table q)
    (_h : ∀ a b, 0 < (pre * step * post) a b) (x y : State q) :
    adjointCounts pre step post (endpointRatio xi (pre * step * post)) x y =
      ∑ a, ∑ b, xi a b * (pre a x * step x y * post y b) / (pre * step * post) a b := by
  unfold adjointCounts
  rw [Matrix.mul_assoc]
  conv_lhs => rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_apply, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Matrix.transpose_apply, endpointRatio]
  ring

/-- A common step-local coincidence probability gives the expected change count. -/
theorem expected_microchanges {q : ℕ} (e : Edge q) (k : ℕ)
    (pathMass : (∑ x : Fin (k + 1) → State q, e.pathWeight x) = 1)
    (stepCoincidence : ∀ j : Fin k,
      (∑ x : Fin (k + 1) → State q,
        if x j.castSucc = x j.succ then e.pathWeight x else 0) = ∑ a, e.joint a a) :
    e.expectedChanges k = (k : ℝ) * (1 - ∑ a, e.joint a a) := by
  classical
  have indicator (x : Fin (k + 1) → State q) :
      ((Finset.univ.filter (fun j : Fin k => x j.castSucc ≠ x j.succ)).card : ℝ) =
        ∑ j : Fin k, if x j.castSucc = x j.succ then 0 else 1 := by
    calc
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin k => x j.castSucc ≠ x j.succ),
          (1 : ℝ) := by simp
      _ = ∑ j : Fin k, if x j.castSucc ≠ x j.succ then (1 : ℝ) else 0 :=
        Finset.sum_filter _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases same : x j.castSucc = x j.succ <;> simp [same]
  have changes (j : Fin k) :
      (∑ x : Fin (k + 1) → State q,
        e.pathWeight x * (if x j.castSucc = x j.succ then 0 else 1)) =
        1 - ∑ a, e.joint a a := by
    have partition :
        (∑ x : Fin (k + 1) → State q,
          e.pathWeight x * (if x j.castSucc = x j.succ then 0 else 1)) +
        (∑ x : Fin (k + 1) → State q,
          if x j.castSucc = x j.succ then e.pathWeight x else 0) = 1 := by
      calc
        _ = ∑ x : Fin (k + 1) → State q, e.pathWeight x := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x _
          by_cases same : x j.castSucc = x j.succ <;> simp [same]
        _ = 1 := pathMass
    rw [stepCoincidence] at partition
    linarith
  unfold Edge.expectedChanges
  simp_rw [indicator, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [changes, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A normalized law cannot have a greater score than all its point assignments. -/
theorem assignment_maximizes_linear_score {n q : ℕ} (T : TreeTables n q)
    (g : Vertex n → State q → ℝ) (h : Vertex n → Table q) :
    ∃ chosen : Vertex n → State q,
      ∀ law : (Vertex n → State q) → ℝ, (∀ x, 0 ≤ law x) → (∑ x, law x) = 1 →
        (∑ x, law x * linearScore (T.assignment x) g h) ≤
          linearScore (T.assignment chosen) g h := by
  classical
  let objective := fun x : Vertex n → State q => linearScore (T.assignment x) g h
  obtain ⟨chosen, _, maximal⟩ := Finset.exists_max_image Finset.univ objective
    ⟨fun _ => 0, Finset.mem_univ _⟩
  refine ⟨chosen, fun law nonneg norm => ?_⟩
  calc
    (∑ x, law x * objective x) ≤ ∑ x, law x * objective chosen :=
      Finset.sum_le_sum fun x mem => mul_le_mul_of_nonneg_left (maximal x mem) (nonneg x)
    _ = objective chosen := by rw [← Finset.sum_mul, norm, one_mul]

private theorem weighted_log_deriv (x y w : ℝ) (pos : 0 < x) :
    HasDerivAt (fun t : ℝ => w * Real.log ((1 - t) * x + t * y))
      ((w / x) * (y - x)) 0 := by
  have linear : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (y - x)).const_add x
  have logDerivative := (linear.log (by simpa using pos.ne')).const_mul w
  have same (t : ℝ) : x + t * (y - x) = (1 - t) * x + t * y := by ring
  simpa [same, div_eq_mul_inv, mul_left_comm, mul_comm] using logDerivative

theorem auxiliary_directional_derivative {n q : ℕ} (T U : TreeTables n q)
    (hmu : ∀ v a, 0 < T.mu v a) (hjoint : ∀ v ≠ 0, ∀ a b, 0 < T.joint v a b)
    (root : State q → ℝ) (depart : Vertex n → State q → ℝ)
    (count : Vertex n → Table q) :
    let g := fun v a => ((if v = 0 then root a else 0) - depart v a) / T.mu v a
    let h := fun v a b => count v a b / T.joint v a b
    HasDerivAt (fun t : ℝ => completeAux (T.interpolate U t) root depart count)
      (linearScore U g h - linearScore T g h) 0 := by
  dsimp only
  let edgeDerivative : ℝ := ∑ v ∈ Finset.univ.erase 0, ∑ a, ∑ b,
    (count v a b / T.joint v a b) * (U.joint v a b - T.joint v a b)
  let rootDerivative : ℝ := ∑ a, (root a / T.mu 0 a) * (U.mu 0 a - T.mu 0 a)
  let departDerivative : ℝ := ∑ v, ∑ a, (depart v a / T.mu v a) * (U.mu v a - T.mu v a)
  have hEdge : HasDerivAt
      (fun t => ∑ v ∈ Finset.univ.erase 0, ∑ a, ∑ b,
        count v a b * Real.log ((1-t)*T.joint v a b + t*U.joint v a b))
      edgeDerivative 0 :=
    HasDerivAt.fun_sum fun v hv => HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      weighted_log_deriv _ _ _ (hjoint v (Finset.mem_erase.mp hv).1 a b)
  have hRoot : HasDerivAt
      (fun t => ∑ a, root a * Real.log ((1-t)*T.mu 0 a + t*U.mu 0 a))
      rootDerivative 0 :=
    HasDerivAt.fun_sum fun a _ => weighted_log_deriv _ _ _ (hmu 0 a)
  have hDepart : HasDerivAt
      (fun t => ∑ v, ∑ a, depart v a * Real.log ((1-t)*T.mu v a + t*U.mu v a))
      departDerivative 0 :=
    HasDerivAt.fun_sum fun v _ => HasDerivAt.fun_sum fun a _ => weighted_log_deriv _ _ _ (hmu v a)
  have rootSum : (∑ v : Vertex n, ∑ a, ((if v = 0 then root a else 0) / T.mu v a) *
      (U.mu v a - T.mu v a)) = rootDerivative := by
    rw [Finset.sum_eq_single 0]
    · simp [rootDerivative]
    · intro v _ ne
      simp [ne]
    · simp
  have component :
      (∑ v, ∑ a, (((if v = 0 then root a else 0) - depart v a) / T.mu v a) *
        (U.mu v a - T.mu v a)) = rootDerivative - departDerivative := by
    simp only [sub_div, sub_mul, Finset.sum_sub_distrib]
    rw [rootSum]
  have difference :
      linearScore U (fun v a => ((if v = 0 then root a else 0) - depart v a) / T.mu v a)
        (fun v a b => count v a b / T.joint v a b) -
      linearScore T (fun v a => ((if v = 0 then root a else 0) - depart v a) / T.mu v a)
        (fun v a b => count v a b / T.joint v a b) =
      edgeDerivative + rootDerivative - departDerivative := by
    have edges := show edgeDerivative =
        (∑ v ∈ Finset.univ.erase 0, ∑ a, ∑ b, count v a b / T.joint v a b * U.joint v a b) -
        (∑ v ∈ Finset.univ.erase 0, ∑ a, ∑ b, count v a b / T.joint v a b * T.joint v a b) by
      simp only [edgeDerivative, mul_sub, Finset.sum_sub_distrib]
    rw [edges]
    unfold linearScore
    simp only [mul_sub, Finset.sum_sub_distrib] at component
    linarith only [component]
  rw [difference]
  exact (hEdge.add hRoot).sub hDepart

end BHRate
