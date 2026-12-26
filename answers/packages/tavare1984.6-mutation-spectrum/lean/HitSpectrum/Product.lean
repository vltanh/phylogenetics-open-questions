module
public import HitSpectrum.Bounds
@[expose] public noncomputable section
namespace HitSpectrum
open Finset Real Filter Topology
open scoped Classical Matrix

theorem distribute {J : Type} [Fintype J] (x : J → ℝ) (d : ℝ) :
    (∑ j, x j)/d = ∑ j, x j/d := by simp only [div_eq_mul_inv,sum_mul]

theorem productLaw {J : Type} [Fintype J] (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) :
    agreeProb x = exp (-(∑ j, psi (x j))) := by
  rw [← sum_neg_distrib,Real.exp_sum]
  apply prod_congr rfl
  intro j _
  have p : 0 < 1+x j := by have := hx j; positivity
  rw [psi,neg_sub,sub_eq_add_neg,exp_add,exp_log p]

theorem squeeze {J : Type} [Fintype J] (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (M : ℝ) (small : ∀ j, x j ≤ M) :
    exp (-(∑ j, x j^2)/2) ≤ agreeProb x ∧
      agreeProb x ≤ exp (-(∑ j, x j^2)/(2*(1+M))) := by
  rw [productLaw x hx,neg_div,neg_div,exp_le_exp,exp_le_exp,neg_le_neg_iff,
    neg_le_neg_iff,distribute,distribute]
  refine ⟨sum_le_sum fun j _ => upper _ (hx j),sum_le_sum fun j _ => ?_⟩
  apply le_trans _ (lower _ (hx j))
  have := hx j
  gcongr
  exact small j

theorem expDiff (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) :
    exp (-a) - exp (-b) ≤ b-a := by
  have r := mul_le_mul_of_nonneg_right (add_one_le_exp (a-b)) (exp_pos (-a)).le
  rw [← exp_add,show a-b + -a = -b by ring] at r
  have l := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr ha))
    (sub_nonneg.mpr h)
  nlinarith

theorem cubic {J : Type} [Fintype J] (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) :
    agreeProb x - exp (-(∑ j, x j^2)/2) ≤ (∑ j, x j^3)/3 := by
  rw [productLaw x hx,neg_div,distribute,distribute]
  have h : 0 ≤ ∑ j, psi (x j) := by
    apply sum_nonneg
    intro j _
    apply le_trans _ (lower _ (hx j))
    have := hx j
    positivity
  refine le_trans (expDiff _ _ h (sum_le_sum fun j _ => upper _ (hx j))) ?_
  rw [← sum_sub_distrib]
  exact sum_le_sum fun j _ => remainder _ (hx j)

theorem oneSite (x : ℝ) (hx : 0 ≤ x) (small : x ≤ 2) :
    (1+x)*exp (-x) - exp (-(x^2/2)) ≤ x^3/3 ∧
    x^2/2*exp (-x) ≤ x^2/2*exp (-(x^2/2)) := by
  constructor
  · have h := cubic (fun _ : Unit => x) (fun _ => hx)
    simpa [agreeProb,neg_div] using h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (neg_le_neg (by nlinarith))

theorem triples (k : ℕ) (h : 3 ≤ k) : 6 ≤ k*(k-1)*(k-2) := by
  apply le_trans (b := 3*2*1) (by decide)
  gcongr <;> omega

end HitSpectrum
