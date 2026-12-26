import CanonicalIndependence.Leading
import CanonicalIndependence.Incidence

noncomputable section
namespace CanonicalIndependence

open MvPolynomial
open scoped BigOperators MonomialOrder

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]
variable [CommRing K] [Nontrivial K]

/-- The distinguished variable is given first priority in the lexicographic order. -/
theorem canonical_independent (H : NormalizedHadamard ι)
    (hN : Fintype.card (Option ι) ≠ 2) : AlgebraicIndependent K (canonical K H) := by
  classical
  let e : Option ι ≃ Fin (Fintype.card ι + 1) :=
    (Equiv.optionCongr (Fintype.equivFin ι)).trans (finSuccEquiv _).symm
  letI : LinearOrder (Option ι) := LinearOrder.lift' e e.injective
  let m : MonomialOrder (Option ι) := MonomialOrder.lex
  have hmin : ∀ j : Option ι, ¬j < none := by
    intro j
    change ¬ e j < e none
    simp [e]
  have hlead (i : Option ι) :
      m.Monic (canonical K H i) ∧ m.degree (canonical K H i) = leadingExponent H i := by
    cases i with
    | none =>
      constructor
      · simpa [canonical, sub_eq_add_neg] using m.monic_X_add_C none (-1 : K)
      · simpa [canonical, leadingExponent] using m.degree_X_sub_C none (1 : K)
    | some i =>
      have hexp : minusExponent H i ≺[m] plusExponent H i := by
        change toLex (minusExponent H i) < toLex (plusExponent H i)
        refine ⟨none, ?_, ?_⟩
        · intro j hj
          exact (hmin j hj).elim
        · simp
      have hd : m.degree (monomial (minusExponent H i) (1 : K)) ≺[m]
          m.degree (monomial (plusExponent H i) (1 : K)) := by
        simpa only [MonomialOrder.degree_monomial, one_ne_zero, ↓reduceIte] using hexp
      constructor
      · change m.leadingCoeff (monomial (plusExponent H i) (1 : K) -
            monomial (minusExponent H i) 1) = 1
        rw [m.leadingCoeff_sub_of_lt hd, m.leadingCoeff_monomial]
      · change m.degree (monomial (plusExponent H i) (1 : K) -
            monomial (minusExponent H i) 1) = plusExponent H i
        rw [m.degree_sub_of_lt hd]
        simp [MonomialOrder.degree_monomial]
  apply independent_of_injective_leading_exponents m (canonical K H) (fun i => (hlead i).1)
  intro a b hab
  apply exponentMap_injective H hN
  have hdeg : ∀ i, m.degree (canonical K H i) = leadingExponent H i := fun i => (hlead i).2
  simpa only [hdeg, exponentMap] using hab

/-- Every chosen subset, in particular the subset belonging to any tree, is independent. -/
theorem canonical_subfamily_independent (H : NormalizedHadamard ι)
    (hN : Fintype.card (Option ι) ≠ 2) (S : Set (Option ι)) :
    AlgebraicIndependent K (fun i : S => canonical K H i.val) :=
  (canonical_independent H hN).comp Subtype.val Subtype.val_injective

end CanonicalIndependence
