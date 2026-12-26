module
public import ResetClock.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ResetClock
open Finset
open scoped Classical

theorem convex {a : ℝ} {p q : Vec} (ha : 0 ≤ a) (hb : a ≤ 1) (hp : Prob p) (hq : Prob q) :
    Prob (mix a p q) := by
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i))
    (mul_nonneg (sub_nonneg.mpr hb) (hq.1 i)), ?_⟩
  simp only [mix, sum_add_distrib, ← mul_sum, hp.2, hq.2]
  ring

theorem kernel {a : ℝ} {q : Vec} (ha : 0 ≤ a) (hb : a ≤ 1) (hq : Prob q) (i : Base) :
    Prob (rowK a q i) := by
  exact convex ha hb ⟨fun j => by dsimp; split <;> norm_num, by simp⟩ hq

theorem propagate (a : ℝ) {p : Vec} (q : Vec) (hp : Prob p) (j : Base) :
    (∑ i, p i * rowK a q i j) = mix a p q j := by
  simp only [rowK, mix, mul_add, sum_add_distrib, ← sum_mul, hp.2, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  simp
  ring

theorem along (a b : ℝ) (p q v : Vec) (i j : Base)
    (hm : mix (a*b) p v = mix b p q) :
    mix b (rowK a p i) q j = rowK (a*b) v i j := by
  have h := congrFun hm j
  simp only [rowK, mix] at h ⊢
  linarith

theorem centered (a b : ℝ) {p : Vec} (q r : Vec) (hp : Prob p) (i j : Base) :
    joint p (rowK a q) (rowK b r) i j - mix a p q i * mix b p r j =
    a*b*((if i=j then p i else 0) - p i * p j) := by
  have eq (x : Base) :
      p x * rowK a q x i * rowK b r x j =
      (if x=i then a*b*(if i=j then p i else 0) + p i*a*((1-b)*r j) else 0) +
      (if x=j then p j*b*((1-a)*q i) else 0) +
      p x * ((1-a)*q i*((1-b)*r j)) := by
    by_cases xi : x = i
    · subst x
      by_cases ij : i = j <;> simp [rowK,mix,ij] <;> ring
    · by_cases xj : x = j
      · subst j
        simp [rowK,mix,xi]
        ring
      · simp [rowK,mix,xi,xj]
        ring
  unfold joint
  simp only [eq, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte,
    ← sum_mul, hp.2, mix]
  ring

theorem trace (a b : ℝ) {p : Vec} (q r : Vec) (hp : Prob p) :
    (∑ i, joint p (rowK a q) (rowK b r) i i) - dot (mix a p q) (mix b p r) =
      a*b*(1 - dot p p) := by
  unfold dot
  rw [← sum_sub_distrib]
  simp only [centered a b q r hp, ↓reduceIte, ← mul_sum, sum_sub_distrib, hp.2]

theorem clock {μ t T : ℝ} (rate : 0 < μ) (root : 0 < T) :
    age T (Real.exp (-μ*(T-t))) (Real.exp (-μ*t)) = t := by
  rw [age, ← Real.exp_add, Real.log_exp, Real.log_exp,
    show -μ*(T-t) + -μ*t = -μ*T by ring]
  field_simp

theorem rescale {d e : ℝ} (he : 0 < e) (Q : Matrix Base Base ℝ) :
    e • ((d/e) • Q) = d • Q := by
  rw [smul_smul, mul_div_cancel₀ _ he.ne']

end ResetClock
