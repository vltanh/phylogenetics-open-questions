module

public import MultiParent.Metric
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem sum_mix (p q : I → ℝ) (t : ℝ) :
    (∑ i, mix p q t i) = (1 - t) * (∑ i, p i) + t * ∑ i, q i := by
  simp only [mix, Finset.sum_add_distrib, Finset.mul_sum]

omit [DecidableEq I] in
theorem mix_dot (p q x : I → ℝ) (t : ℝ) :
    (∑ i, mix p q t i * x i) =
      (1 - t) * (∑ i, p i * x i) + t * ∑ i, q i * x i := by
  simp only [mix, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

omit [DecidableEq I] in
theorem mix_pendant (D : AttachmentData I) (p q : I → ℝ) (t : ℝ) (i : I) :
    weightedPendant D (mix p q t) i =
      (1 - t) * weightedPendant D p i + t * weightedPendant D q i := by
  unfold weightedPendant
  rw [mix_dot, mix_dot]
  ring

omit [DecidableEq I] in
theorem mix_child (D : AttachmentData I) (p q : I → ℝ) (t : ℝ) :
    affineChild D (mix p q t) = (1 - t) * affineChild D p + t * affineChild D q := by
  have hw : weightedPendant D (mix p q t) =
      mix (weightedPendant D p) (weightedPendant D q) t := funext (mix_pendant D p q t)
  unfold affineChild
  rw [hw, sum_mix, mix_dot]
  ring

omit [DecidableEq I] in
theorem mix_law (p q : I → ℝ) (hp : Law p) (hq : Law q)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : Law (mix p q t) := by
  constructor
  · intro i
    rcases ht.eq_or_lt with h|h
    · simp [mix, ← h, hp.pos i]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hu) (hp.pos i).le) (mul_pos h (hq.pos i))
  · rw [sum_mix, hp.sum, hq.sum]
    ring

omit [Fintype I] [DecidableEq I] in
theorem mix_bound (s t x y a b c : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : x ≤ a * c) (hy : y ≤ b * c) :
    s * x + t * y ≤ (s * a + t * b) * c := by
  rw [add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)

omit [Fintype I] [DecidableEq I] in
theorem mix_side_bound (s t x y a b c : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : 2 * x ≤ a * c) (hy : 2 * y ≤ b * c) :
    2 * (s * x + t * y) ≤ (s * a + t * b) * c := by
  rw [mul_add, mul_left_comm 2 s, mul_left_comm 2 t]
  exact mix_bound _ _ _ _ _ _ _ hs ht hx hy

omit [DecidableEq I] in
theorem feasible_segment (D : AttachmentData I) (C : Finset I) (b p q : I → ℝ)
    (hp : Feasible D C b p) (hq : Feasible D C b q)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : Feasible D C b (mix p q t) := by
  have hs := sub_nonneg.mpr hu
  refine ⟨mix_law p q hp.law hq.law t ht hu, hp.diag, hp.symm, hp.outer, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mix_child]
    exact add_nonneg (mul_nonneg hs hp.child) (mul_nonneg ht hq.child)
  · intro i hi
    rw [mix_pendant, hp.marked i hi, hq.marked i hi, mix, add_mul, mul_assoc, mul_assoc]
  · intro i
    rw [mix_pendant]
    exact add_nonneg (mul_nonneg hs (hp.pendant i)) (mul_nonneg ht (hq.pendant i))
  · intro i
    rw [mix_pendant]
    exact mix_bound _ _ _ _ _ _ _ hs ht (hp.depth i) (hq.depth i)
  · intro i j hij
    rw [mix_pendant]
    exact mix_side_bound _ _ _ _ _ _ _ hs ht (hp.side i j hij) (hq.side i j hij)
  · intro i j k hij hik hjk
    rw [mix_pendant]
    exact mix_side_bound _ _ _ _ _ _ _ hs ht
      (hp.triangle i j k hij hik hjk) (hq.triangle i j k hij hik hjk)

omit [Fintype I] [DecidableEq I] in
theorem mix_injective (p q : I → ℝ) (hne : p ≠ q) : Function.Injective (mix p q) := by
  intro s t h
  by_contra hn
  apply hne
  funext i
  have hi := congrFun h i
  unfold mix at hi
  have : (s - t) * (p i - q i) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hn))

/-- Any two distinct feasible laws give a continuum of realizations. -/
theorem metric_segment (D : AttachmentData I) (C : Finset I) (b p q : I → ℝ)
    (hp : Feasible D C b p) (hq : Feasible D C b q) (hne : p ≠ q) :
    Function.Injective (mix p q) ∧
      ∀ t, 0 ≤ t → t ≤ 1 →
        Law (mix p q t) ∧ MetricScaffold (decode (mix p q t) D) ∧
        (∀ i ∈ C, (decode (mix p q t) D).pendant i = b i) ∧
        attachmentData (mix p q t) (decode (mix p q t) D) = D := by
  refine ⟨mix_injective p q hne, ?_⟩
  intro t ht hu
  exact (metric_fiber _ _ _ _ _).mpr ⟨feasible_segment D C b p q hp hq t ht hu, rfl⟩

end

end MultiParent
