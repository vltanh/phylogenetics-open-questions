import FlowBounds.Defs

noncomputable section
open scoped BigOperators
open Finset

namespace FlowBounds

theorem l2_nonneg {E : Type*} [Fintype E] (x : E → ℝ) : 0 ≤ l2 x := norm_nonneg _

@[simp] theorem l2_zero {E : Type*} [Fintype E] : l2 (0 : E → ℝ) = 0 := by
  simp [l2]

theorem l2_sq {E : Type*} [Fintype E] (x : E → ℝ) : l2 x ^ 2 = ∑ e, x e ^ 2 := by
  exact EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)

theorem l2_add_le {E : Type*} [Fintype E] (x y : E → ℝ) :
    l2 (x + y) ≤ l2 x + l2 y := by
  change ‖(WithLp.toLp 2 x : EuclideanSpace ℝ E) + WithLp.toLp 2 y‖ ≤ _
  exact norm_add_le _ _

section Certificate
variable {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
variable {C : Axis K I J → Axis K I J → Prop}

theorem lift_sub (w : CoefficientCertificate C) (x y : Axis K I J → ℝ) :
    lift w (x - y) = lift w x - lift w y := by
  funext e
  rcases e with k | (ij | (i | j)) <;> simp [lift] <;> ring

/-- Exact Gram identity. All cross-terms occur only on incompatible pairs. -/
theorem lift_sq (w : CoefficientCertificate C) (x : Axis K I J → ℝ) :
    l2 (lift w x) ^ 2 = l2 x ^ 2 -
      2 * ∑ i, ∑ j, w.alpha i j * w.beta i j *
        x (.inr (.inl i)) * x (.inr (.inr j)) := by
  have left (i : I) :
      (∑ j, (w.alpha i j * x (.inr (.inl i))) ^ 2) +
          (w.mu i * x (.inr (.inl i))) ^ 2 = x (.inr (.inl i)) ^ 2 := by
    simp only [mul_pow, ← Finset.sum_mul]
    rw [← add_mul, w.left_budget]
    ring
  have right (j : J) :
      (∑ i, (w.beta i j * x (.inr (.inr j))) ^ 2) +
          (w.nu j * x (.inr (.inr j))) ^ 2 = x (.inr (.inr j)) ^ 2 := by
    simp only [mul_pow, ← Finset.sum_mul]
    rw [← add_mul, w.right_budget]
    ring
  have expand (i : I) (j : J) :
      (w.alpha i j * x (.inr (.inl i)) - w.beta i j * x (.inr (.inr j))) ^ 2 =
        (w.alpha i j * x (.inr (.inl i))) ^ 2 +
        (w.beta i j * x (.inr (.inr j))) ^ 2 -
        2 * (w.alpha i j * w.beta i j * x (.inr (.inl i)) * x (.inr (.inr j))) := by
    ring
  rw [l2_sq, l2_sq]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, lift, expand,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have swap :
      (∑ i, ∑ j, (w.beta i j * x (.inr (.inr j))) ^ 2) =
      ∑ j, ∑ i, (w.beta i j * x (.inr (.inr j))) ^ 2 := Finset.sum_comm
  rw [swap]
  have hl := congrArg (fun f : I → ℝ => ∑ i, f i) (funext left)
  have hr := congrArg (fun f : J → ℝ => ∑ j, f j) (funext right)
  simp only [Finset.sum_add_distrib] at hl hr
  linarith

theorem sameOrthant_cross_zero (w : CoefficientCertificate C)
    {x y : Axis K I J → ℝ} (h : SameOrthant C x y) (i : I) (j : J) :
    w.alpha i j * w.beta i j *
      (x (.inr (.inl i)) - y (.inr (.inl i))) *
      (x (.inr (.inr j)) - y (.inr (.inr j))) = 0 := by
  by_cases hi : x (.inr (.inl i)) - y (.inr (.inl i)) = 0
  · simp [hi]
  by_cases hj : x (.inr (.inr j)) - y (.inr (.inr j)) = 0
  · simp [hj]
  have left : x (.inr (.inl i)) ≠ 0 ∨ y (.inr (.inl i)) ≠ 0 := by
    by_contra hn
    simp only [not_or, not_not] at hn
    exact hi (by rw [hn.1, hn.2]; ring)
  have right : x (.inr (.inr j)) ≠ 0 ∨ y (.inr (.inr j)) ≠ 0 := by
    by_contra hn
    simp only [not_or, not_not] at hn
    exact hj (by rw [hn.1, hn.2]; ring)
  rw [w.support i j (h.2.2 _ _ left right)]
  ring

/-- The lift is an isometry on each individual compatible orthant. -/
theorem lift_segment (w : CoefficientCertificate C)
    {x y : Axis K I J → ℝ} (h : SameOrthant C x y) :
    l2 (lift w x - lift w y) = l2 (x - y) := by
  rw [← lift_sub]
  have hs := lift_sq w (x - y)
  have hz : (∑ i, ∑ j, w.alpha i j * w.beta i j *
      (x - y) (.inr (.inl i)) * (x - y) (.inr (.inr j))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    exact sameOrthant_cross_zero w h i j
  rw [hz, mul_zero, sub_zero] at hs
  exact (sq_eq_sq₀ (l2_nonneg _) (l2_nonneg _)).mp hs

/-- The lift contracts the intrinsic length of every finite orthant path. -/
theorem chain_lower (w : CoefficientCertificate C) {x y : Axis K I J → ℝ}
    (p : Chain C x y) : l2 (lift w x - lift w y) ≤ p.length := by
  induction p with
  | nil x => simp [Chain.length]
  | @cons x y z h p ih =>
      calc
        l2 (lift w x - lift w z) =
            l2 ((lift w x - lift w y) + (lift w y - lift w z)) := by
          congr 1
          funext e
          simp only [Pi.sub_apply, Pi.add_apply]
          ring
        _ ≤ l2 (lift w x - lift w y) + l2 (lift w y - lift w z) := l2_add_le _ _
        _ = l2 (x - y) + l2 (lift w y - lift w z) := by rw [lift_segment w h]
        _ ≤ l2 (x - y) + p.length := add_le_add_right ih _
        _ = (Chain.cons h p).length := rfl

end Certificate

section Paths
variable {E : Type*} [Fintype E] {C : E → E → Prop}

theorem zero_segment {x : E → ℝ} (hx : Admissible C x) : SameOrthant C x 0 := by
  refine ⟨hx.1, fun _ => le_rfl, ?_⟩
  intro e f he hf
  exact hx.2 e f (by simpa using he) (by simpa using hf)

theorem segment_zero {y : E → ℝ} (hy : Admissible C y) : SameOrthant C 0 y := by
  refine ⟨fun _ => le_rfl, hy.1, ?_⟩
  intro e f he hf
  exact hy.2 e f (by simpa using he) (by simpa using hf)

def coneChain {x y : E → ℝ} (hx : Admissible C x) (hy : Admissible C y) : Chain C x y :=
  .cons (zero_segment hx) (.cons (segment_zero hy) (.nil y))

theorem chain_length_nonneg {x y : E → ℝ} (p : Chain C x y) : 0 ≤ p.length := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (l2_nonneg _) ih

theorem intrinsic_nonneg {x y : E → ℝ} (hx : Admissible C x) (hy : Admissible C y) :
    0 ≤ intrinsicDistance C x y := by
  apply le_csInf (s := {r : ℝ | ∃ p : Chain C x y, p.length = r})
    ⟨(coneChain hx hy).length, coneChain hx hy, rfl⟩
  rintro r ⟨p, rfl⟩
  exact chain_length_nonneg p

theorem intrinsic_le_chain {x y : E → ℝ} (p : Chain C x y) :
    intrinsicDistance C x y ≤ p.length := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨p, rfl⟩
    exact chain_length_nonneg p
  · exact ⟨p, rfl⟩

end Paths

theorem lift_intrinsic_lower {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    {C : Axis K I J → Axis K I J → Prop} (w : CoefficientCertificate C)
    {x y : Axis K I J → ℝ} (hx : Admissible C x) (hy : Admissible C y) :
    l2 (lift w x - lift w y) ≤ intrinsicDistance C x y := by
  apply le_csInf (s := {r : ℝ | ∃ p : Chain C x y, p.length = r})
    ⟨(coneChain hx hy).length, coneChain hx hy, rfl⟩
  rintro r ⟨p, rfl⟩
  exact chain_lower w p

end FlowBounds
