import CanonicalIndependence.Defs

/-! The standard distinct-leading-monomials proof, stated as actual algebraic independence. -/
noncomputable section
namespace CanonicalIndependence

open MvPolynomial
open scoped BigOperators MonomialOrder

variable {α σ K : Type*} [Fintype α] [CommRing K] [Nontrivial K]

/-- Monic polynomials whose additive leading-exponent map is injective are
algebraically independent, over an arbitrary nontrivial commutative ring. -/
theorem independent_of_injective_leading_exponents (m : MonomialOrder σ)
    (f : α → MvPolynomial σ K) (hm : ∀ i, m.Monic (f i))
    (hinj : Function.Injective (fun a : α →₀ ℕ => ∑ i, a i • m.degree (f i))) :
    AlgebraicIndependent K f := by
  classical
  let E : (α →₀ ℕ) → (σ →₀ ℕ) := fun a => ∑ i, a i • m.degree (f i)
  let M : (α →₀ ℕ) → MvPolynomial σ K := fun a => ∏ i, f i ^ a i
  have hMmonic : ∀ a, m.Monic (M a) := by
    intro a
    exact MonomialOrder.Monic.prod (fun i _ => (hm i).pow)
  have hMdeg : ∀ a, m.degree (M a) = E a := by
    intro a
    change m.degree (∏ i, f i ^ a i) = ∑ i, a i • m.degree (f i)
    rw [m.degree_prod_of_regular]
    · apply Finset.sum_congr rfl
      intro i _
      apply m.degree_pow_of_pow_leadingCoeff_ne_zero
      simp [(hm i).leadingCoeff_eq_one]
    · intro i _
      rw [((hm i).pow).leadingCoeff_eq_one]
      exact isRegular_one
  have hMcoeff : ∀ a, (M a).coeff (E a) = 1 := by
    intro a
    rw [← hMdeg a]
    exact (hMmonic a).leadingCoeff_eq_one
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hpn
  have hs : p.support.Nonempty := by
    simpa only [Finset.nonempty_iff_ne_empty, support_eq_empty] using hpn
  obtain ⟨a, ha, hmax⟩ := p.support.exists_max_image (fun b => m.toSyn (E b)) hs
  have hmaxlt : ∀ b ∈ p.support, b ≠ a → E b ≺[m] E a := by
    intro b hb hba
    exact lt_of_le_of_ne (hmax b hb) (fun h => hba (hinj (m.toSyn.injective h)))
  have heval : aeval f p = ∑ b ∈ p.support, C (p.coeff b) * M b := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [aeval_monomial, Finsupp.prod_fintype]
    · rfl
    · intro i
      exact pow_zero _
  have hcoeff : (aeval f p).coeff (E a) = p.coeff a := by
    rw [heval, coeff_sum]
    simp only [coeff_C_mul]
    rw [Finset.sum_eq_single a]
    · simp [hMcoeff]
    · intro b hb hba
      have hz : (M b).coeff (E a) = 0 :=
        m.coeff_eq_zero_of_lt (by rw [hMdeg]; exact hmaxlt b hb hba)
      rw [hz, mul_zero]
    · intro h
      exact (h ha).elim
  have hane : p.coeff a ≠ 0 := mem_support_iff.mp ha
  apply hane
  rw [← hcoeff, hp]
  exact coeff_zero _

theorem two_family_independent (K : Type*) [CommRing K] :
    AlgebraicIndependent K (twoFamily K) := by
  let g : Bool → MvPolynomial Bool K := fun b =>
    if b then X false + 1 - X true else X false + 1
  have hleft : (aeval g).comp (aeval (twoFamily K)) =
      AlgHom.id K (MvPolynomial Bool K) := by
    ext b
    cases b <;> simp [twoFamily, g] <;> ring
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q h
  have hh := congrArg (aeval g) h
  simpa only [← AlgHom.comp_apply, hleft, AlgHom.id_apply] using hh

end CanonicalIndependence
