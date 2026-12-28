module

public import DistanceMoments.Product

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X H : Type} [Fintype H] {p : H → ℝ} {s : Switch H} {i j h : H}
    {Z : Switch H → Metric X} {u : H → Metric X} {Q : Quartet X}
open scoped Classical

lemma expect_quad (p : H → ℝ) (Y : Switch H → ℝ) (a b : ℝ)
    (m : expect p Y = 0) (v : expect p (fun s => (Y s)^2) = b) :
    expect p (fun s => ((Y s)^2 - a * Y s - b)^2) =
      expect p (fun s => (Y s)^4) - 2 * a * expect p (fun s => (Y s)^3) +
      a^2 * b - b^2 := by
  have t (x : ℝ) : (x^2 - a*x - b)^2 =
      x^4 - (2*a)*x^3 + (a^2 - 2*b)*x^2 + (2*a*b)*x + b^2 := by ring
  simp only [t,expect_add,expect_sub,expect_smul,expect_const,m,v]
  ring

lemma Affine.residual (a : Affine Z u) (p : H → ℝ) (Q : Quartet X)
    (v : 0 < (moments p Z Q).v) :
    (moments p Z Q).residual =
    expect p (fun s => ((DistanceMoments.contrast p Z Q s)^2 -
      ((moments p Z Q).t / (moments p Z Q).v) * DistanceMoments.contrast p Z Q s -
      (moments p Z Q).v)^2) := by
  let m := moments p Z Q
  rw [expect_quad p _ _ (moments p Z Q).v (a.contrast_mean p Q) rfl]
  change m.q - m.v^2 - m.t^2 / m.v = m.q - 2 * (m.t / m.v) * m.t + (m.t / m.v)^2 * m.v - m.v^2
  have d : m.v ≠ 0 := v.ne'
  field_simp
  ring

lemma Affine.quadratic (a : Affine Z u) (hp : Interior p)
    (v : (moments p Z Q).accepted) (s : Switch H) :
    (DistanceMoments.contrast p Z Q s)^2 -
      ((moments p Z Q).t / (moments p Z Q).v) * DistanceMoments.contrast p Z Q s -
      (moments p Z Q).v = 0 := by
  have m := v.2
  rw [a.residual p Q v.1,expect,sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hp.weight_pos i).le (sq_nonneg _))] at m
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (m s (mem_univ _))).resolve_left (hp.weight_pos s).ne')

lemma Affine.set_bit [DecidableEq H] (a : Affine Z u) (p : H → ℝ) (Q : Quartet X)
    (s : Switch H) (m : s i = false) :
    DistanceMoments.contrast p Z Q (Function.update s i true) =
      DistanceMoments.contrast p Z Q s + Q.eval (u i) := by
  rw [a.contrast,a.contrast,← sub_eq_iff_eq_add',← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_univ _)]
  · simp [noise,bit,m]
    ring
  intro j _ v
  simp [noise,Function.update_of_ne v]

lemma Affine.no_pair (a : Affine Z u) (hp : Interior p)
    (v : (moments p Z Q).accepted) (m : i ≠ j) :
    Q.eval (u i) * Q.eval (u j) = 0 := by
  let z : Switch H := fun _ => false
  let y := Function.update z i true
  have i₀ := a.quadratic hp v z
  have i₁ := a.quadratic hp v (Function.update z i true)
  have j₁ := a.quadratic hp v (Function.update z j true)
  have b := a.quadratic hp v (Function.update y j true)
  rw [a.set_bit p Q y (i := j) (Function.update_of_ne m.symm _ _)] at b
  unfold y at b
  rw [a.set_bit p Q z (i := i) rfl] at b i₁
  rw [a.set_bit p Q z (i := j) rfl] at j₁
  linear_combination (b - i₁ - j₁ + i₀) / 2

lemma Affine.isolation (a : Affine Z u) (hp : Interior p) (v : (moments p Z Q).accepted) :
    ∃ h, Isolates Q u h := by
  have t : ∃ i, Q.eval (u i) ≠ 0 := by
    by_contra! m
    have k := v.1
    change 0 < expect p (fun s => (DistanceMoments.contrast p Z Q s)^2) at k
    simp [a.contrast,m,expect_const] at k
  obtain ⟨i,k⟩ := t
  exact ⟨i,k,fun j b => (mul_eq_zero.mp (a.no_pair hp v b)).resolve_right k⟩

lemma Affine.identities (a : Affine Z u) (p : H → ℝ) (q : Isolates Q u i) :
    let m := moments p Z Q
    let k := Q.eval (u i)
    m.v = k^2 * variance (p i) ∧
    m.t = k * (1 - 2 * p i) * m.v ∧
    ∀ xy, m.g xy = k * variance (p i) * u i xy := by
  let k := Q.eval (u i)
  let Y := DistanceMoments.contrast p Z Q
  have r (s) : Y s = k * noise p i s := a.unique q p _
  have v : expect p (fun s => (Y s)^2) = k^2 * variance (p i) := by
    simp only [r,mul_pow,expect_smul]
    rw [show (fun s => (noise p i s)^2) = fun s => noise p i s * noise p i s by
      funext;rw [sq],noise_var]
  have f (s) : (Y s)^2 = (k * (1-2*p i))*Y s + k^2 * variance (p i) := by
    rw [r,mul_pow,noise_sq]
    ring
  refine ⟨v,?_,?_⟩
  · change expect p (fun s => (Y s)^3) = _ * expect p (fun s => (Y s)^2)
    have t (s) : (Y s)^3 = (k * (1-2*p i))*(Y s)^2 + (k^2 * variance (p i)) * Y s := by
      linear_combination Y s * f s
    simp only [t,expect_add,expect_smul,show expect p Y = 0 from a.contrast_mean p Q,
      mul_zero,add_zero]
    rfl
  intro xy
  change expect p (fun s => (Z s xy - mean p Z xy) * Y s) = _
  have b (s : Switch H) : (Z s xy - mean p Z xy) * Y s =
      ∑ j, (k * u j xy) * (noise p j s * noise p i s) := by
    rw [r,a.centered,sum_mul]
    exact sum_congr rfl (fun j _ => by ring)
  simp only [b,expect_sum,expect_smul]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [noise_var];ring
  exact fun j _ d => by rw [noise_cross p d,mul_zero]

end
end DistanceMoments
