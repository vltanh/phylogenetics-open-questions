module

public import ReticulationMoments.Rules

public import Mathlib.Algebra.MvPolynomial.Funext

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

lemma positive_square {α : Type} [MeasurableSpace α] [TopologicalSpace α] [CompactSpace α]
    [OpensMeasurableSpace α] (μ : ProbabilityMeasure α) (full : FullSupport μ)
    {f : α → ℝ} (c : Continuous f) (nz : ∃ x, f x ≠ 0) :
    0 < ∫ x, f x * f x ∂(μ : Measure α) := by
  let _ : Measure.IsOpenPosMeasure (μ : Measure α) := ⟨full⟩
  obtain ⟨x,hx⟩ := nz
  exact integral_pos_of_integrable_nonneg_ne_zero (c.mul c) (compact_int μ (c.mul c))
    (fun y => mul_self_nonneg _) (x := x) (mul_ne_zero hx hx)

variable {J : Type} [Fintype R] [Fintype J]

def series (a : J → R → ℕ) (c : J → ℝ) (g : Point R) :=
  ∑ j, c j * monoTerm (a j) g

lemma series_continuous (a : J → R → ℕ) (c : J → ℝ) : Continuous (series a c) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (mono_continuous _)

lemma separates (a : J → R → ℕ) (ha : Function.Injective a)
    (c : J → ℝ) (z : ∀ g, series a c g = 0) : c = 0 := by
  classical
  let p (j : J) := Finsupp.equivFunOnFinite.symm (a j)
  have hp : Function.Injective p := Finsupp.equivFunOnFinite.symm.injective.comp ha
  have eq : (∑ j, MvPolynomial.monomial (p j) (c j)) = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.Icc 0 1) (fun _ => Set.Icc_infinite zero_lt_one)
    intro v hv
    rw [map_zero,map_sum]
    refine Eq.trans ?_ (z (fun r => ⟨v r, hv r trivial⟩))
    apply sum_congr rfl
    intro j _
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [monoTerm,p]
  funext i
  have e := congrArg (fun u : MvPolynomial R ℝ => u.coeff (p i)) eq
  simpa [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,hp.eq_iff] using e

end

end ReticulationMoments.Proof
