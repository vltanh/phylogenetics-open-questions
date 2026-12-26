module
public import MixtureRisk.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

theorem factorize {X Y I J : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype J] [Nonempty J]
    (s : I → X) (t : I → Y) (Q : I → ℝ)
    (w : J → ℝ) (A : J → X → ℝ) (B : J → Y → ℝ)
    (hw : law w) (ha : ∀ j, law (A j)) (hb : ∀ j, law (B j))
    (fac : ∀ i, Q i = ∑ j, w j*A j (s i)*B j (t i)) :
    separable Q s t (q J) := by
  have hq : 0 < q J := by
    unfold q
    exact_mod_cast Fintype.card_pos
  refine ⟨fun x => (∑ j, A j x) / q J, fun y => ∑ j, w j * B j y, ?_, ?_, ?_⟩
  · refine ⟨fun x => div_nonneg (sum_nonneg fun j _ => (ha j).1 x) hq.le, ?_⟩
    rw [← sum_div, sum_comm]
    simp [fun j => (ha j).2, q, Fintype.card_ne_zero]
  · refine ⟨fun y => sum_nonneg fun j _ => mul_nonneg (hw.1 j) ((hb j).1 y), ?_⟩
    rw [sum_comm]
    simp_rw [← mul_sum, fun j => (hb j).2, mul_one]
    exact hw.2
  · intro i
    rw [fac, mul_div_cancel₀ _ hq.ne', mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mul_comm (w j), mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (single_le_sum (fun k _ => (ha k).1 (s i)) hj)
      (mul_nonneg (hw.1 j) ((hb j).1 (t i)))

variable {X Y I : Type} [Fintype I] [Fintype X] [Fintype Y]

theorem project (p : I → ℝ) (s : I → X) (f : X → ℝ) :
    mean (marginal p s) f = mean p (fun i => f (s i)) := by
  unfold mean marginal
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Fintype X] in
private theorem surj_of_positive (p : I → ℝ) (s : I → X)
    (h : ∀ x, 0 < marginal p s x) : Function.Surjective s := by
  intro x
  by_contra! hno
  exact (h x).ne' (by simp [marginal, hno])

private theorem mean_best (p : I → ℝ) (s : I → X) (a : X → ℝ)
    (hp : law p) (hs : ∀ x, 0 < marginal p s x)
    (ha : law a) (h : ∀ x, 0 < a x) :
    mean p (fun i => Real.log (a (s i))) ≤ mean p (fun i => Real.log (marginal p s (s i))) := by
  have unit : ∑ x, marginal p s x = 1 := by
    simpa [mean, hp.2] using project p s (fun _ => 1)
  rw [← project p s (fun x => Real.log (a x)),
      ← project p s (fun x => Real.log (marginal p s x))]
  unfold mean
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ x, (a x - marginal p s x) := by
      refine sum_le_sum fun x _ => ?_
      have aux := Real.log_le_sub_one_of_pos (div_pos (h x) (hs x))
      rw [Real.log_div (h x).ne' (hs x).ne'] at aux
      have step := mul_le_mul_of_nonneg_left aux (hs x).le
      rwa [mul_sub, mul_sub, mul_div_cancel₀ _ (hs x).ne', mul_one] at step
    _ = 0 := by rw [sum_sub_distrib, ha.2, unit, sub_self]

private theorem log_product (p : I → ℝ) (a b : I → ℝ) (r : ℝ)
    (hr : 0 < r) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    score p (fun i => r*a i*b i) =
      mean p (fun _ => Real.log r) + mean p (fun i => Real.log (a i)) +
        mean p (fun i => Real.log (b i)) := by
  unfold score mean
  simp_rw [fun i => Real.log_mul (mul_pos hr (ha i)).ne' (hb i).ne',
    fun i => Real.log_mul hr.ne' (ha i).ne', mul_add, sum_add_distrib]

theorem split_bound (s : I → X) (t : I → Y) (p Q : I → ℝ) (r : ℝ)
    (hp : law p) (hr : 0 < r) (hq : ∀ i, 0 < Q i)
    (left : ∀ x, 0 < marginal p s x) (right : ∀ y, 0 < marginal p t y)
    (factor : separable Q s t r) :
    score p Q ≤ score p (fun i => r*marginal p s (s i)*marginal p t (t i)) := by
  obtain ⟨μ, ν, hμ, hν, hle⟩ := factor
  have hprod (i : I) := (hq i).trans_le (hle i)
  have hμpos (x : X) : 0 < μ x := by
    obtain ⟨i, rfl⟩ := surj_of_positive p s left x
    exact (hμ.1 _).lt_of_ne (fun he => (hprod i).ne' (by rw [← he, mul_zero, zero_mul]))
  have hνpos (y : Y) : 0 < ν y := by
    obtain ⟨i, rfl⟩ := surj_of_positive p t right y
    exact (hν.1 _).lt_of_ne (fun he => (hprod i).ne' (by rw [← he, mul_zero]))
  refine le_trans (b := score p (fun i => r*μ (s i)*ν (t i))) ?_ ?_
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (hq i) (hle i)) (hp.1 i)
  · rw [log_product p (fun i => μ (s i)) (fun i => ν (t i)) r hr
          (fun i => hμpos _) (fun i => hνpos _),
        log_product p (fun i => marginal p s (s i)) (fun i => marginal p t (t i)) r hr
          (fun i => left _) (fun i => right _)]
    exact add_le_add (add_le_add le_rfl (mean_best p s μ hp left hμ hμpos))
      (mean_best p t ν hp right hν hνpos)

end MixtureRisk
