module

public import RareDiscordance.BetaMoments

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


open ProbabilityTheory

variable {I X : Type*} [Fintype I] [Fintype X]

/-- `lem:moments` Independent beta coordinates integrate monomials by products. -/
theorem beta_product (a b : I → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (d : Powers I) :
    ∫ x, monomial d x ∂betaPrior a b = betaProduct a b d := by
  have (i : I) : IsProbabilityMeasure (betaMeasure ↑(a i) ↑(b i)) :=
    isProbabilityMeasureBeta (by exact_mod_cast ha i) (by exact_mod_cast hb i)
  unfold betaPrior monomial betaProduct
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ (d i).1 * (1 - x) ^ (d i).2)]
  exact Finset.prod_congr rfl fun i _ => beta_integral (ha i) (hb i) _ _

lemma integrable_monomial (a b : I → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (d : Powers I) :
    Integrable (monomial d) (betaPrior a b) := by
  by_contra hn
  have h : 0 < betaProduct a b d := by
    refine Finset.prod_pos fun i _ => Rat.cast_pos.mpr ?_
    exact div_pos (mul_pos (rising_pos (ha i) _) (rising_pos (hb i) _))
      (rising_pos (add_pos (ha i) (hb i)) _)
  rw [← beta_product a b ha hb, integral_undef hn] at h
  exact lt_irrefl _ h

lemma monomial_add (d e : Powers I) (x : I → ℝ) :
    monomial (d + e) x = monomial d x * monomial e x := by
  simp only [monomial, Pi.add_apply, Prod.fst_add, Prod.snd_add, pow_add,
    Finset.prod_mul_distrib]
  ring

lemma model_cons (inc : X → Powers I) (l : X → ℝ) (ls : List (X → ℝ)) (d : Powers I) :
    integratedModel inc (l :: ls) d =
      fun x => ∑ c, l c * integratedModel inc ls (d + inc c) x := by
  funext x
  unfold integratedModel
  erw [Fin.prod_univ_succ (fun i : Fin (ls.length + 1) =>
    ∑ c, (l :: ls).get i c * monomial (inc c) x), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [monomial_add]
  rw [mul_assoc, mul_assoc, mul_left_comm (l c)]
  rfl

/-- `thm:integration` Propagation gives the integral for arbitrary exponent increments. -/
theorem integrated_propagate (a b : I → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (inc : X → Powers I) (ls : List (X → ℝ)) (d : Powers I) :
    Integrable (integratedModel inc ls d) (betaPrior a b) ∧
      ∫ x, integratedModel inc ls d x ∂betaPrior a b =
        propagate inc (betaProduct a b) ls d := by
  induction ls generalizing d with
  | nil =>
    have hh : integratedModel inc [] d = monomial d := by
      funext x
      simp [integratedModel]
    rw [hh]
    exact ⟨integrable_monomial a b ha hb d, beta_product a b ha hb d⟩
  | cons l ls ih =>
    have hh (c : X) (_ : c ∈ Finset.univ) : Integrable
        (fun x => l c * integratedModel inc ls (d + inc c) x) (betaPrior a b) :=
      (ih _).1.const_mul _
    rw [model_cons, integral_finsetSum _ hh, propagate]
    refine ⟨integrable_finsetSum _ hh, Finset.sum_congr rfl fun c _ => ?_⟩
    rw [integral_const_mul, (ih _).2]

omit [Fintype I] in
/-- `thm:integration` The exponent recursion enumerates the product expansion. -/
theorem propagate_assignments (inc : X → Powers I) (pay : Powers I → ℝ)
    (ls : List (X → ℝ)) (d : Powers I) :
    propagate inc pay ls d = ∑ z : Fin ls.length → X,
      (∏ i, ls.get i (z i)) * pay (d + ∑ i, inc (z i)) := by
  induction ls generalizing d with
  | nil => simp [propagate]
  | cons l ls ih =>
    erw [propagate, sum_prepend (n := ls.length) (fun z : Fin (ls.length + 1) → X =>
      (∏ i, (l :: ls).get i (z i)) * pay (d + ∑ i, inc (z i)))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    erw [Fin.prod_univ_succ (fun i : Fin (ls.length + 1) => (l :: ls).get i (prepend c z i)),
      Fin.sum_univ_succ (fun i : Fin (ls.length + 1) => inc (prepend c z i)),
      add_assoc, mul_assoc]
    rfl

end RareDiscordance
