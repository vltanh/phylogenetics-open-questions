import Mathlib

/-!
# Injective marginals of finite independent product laws

This file supplies the placement-to-law bridge: selecting distinct coordinates of
an independent background has exactly the corresponding product law.  The result
is an identity for every commutative-semiring-valued observable, not an assumed equality of
score distributions.  Nonnegativity is unnecessary for the algebraic identity;
the probability application adds it separately.

-/

namespace ConsistentScan

open scoped Classical

open scoped BigOperators

noncomputable section

variable {K : Type*} [CommSemiring K]

theorem product_mass_one {U A : Type*} [Fintype U] [Fintype A]
    (p : U → A → K) (hp : ∀ u, ∑ a, p u a = 1) :
    (∑ x : U → A, ∏ u, p u (x u)) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp only [hp, Finset.prod_const_one]

theorem marginal_sum_type {V W A : Type*}
    [Fintype V] [Fintype W] [Fintype A]
    (p : V ⊕ W → A → K)
    (hp : ∀ w, ∑ a, p (Sum.inr w) a = 1)
    (h : (V → A) → K) :
    (∑ x : V ⊕ W → A,
      (∏ u, p u (x u)) * h (fun v => x (Sum.inl v))) =
    ∑ y : V → A, (∏ v, p (Sum.inl v) (y v)) * h y := by
  classical
  calc
    _ = ∑ yz : (V → A) × (W → A),
        ((∏ v, p (Sum.inl v) (yz.1 v)) *
          (∏ w, p (Sum.inr w) (yz.2 w))) * h yz.1 := by
      refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W A) _ _ ?_
      intro x
      change (∏ u, p u (x u)) * h (fun v => x (Sum.inl v)) =
        ((∏ v, p (Sum.inl v) (x (Sum.inl v))) *
          (∏ w, p (Sum.inr w) (x (Sum.inr w)))) *
            h (fun v => x (Sum.inl v))
      rw [Fintype.prod_sum_type]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro y _
      calc
        _ = ((∏ v, p (Sum.inl v) (y v)) * h y) *
            (∑ z : W → A, ∏ w, p (Sum.inr w) (z w)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          ring
        _ = _ := by
          rw [product_mass_one (fun w => p (Sum.inr w)) hp, mul_one]

set_option maxHeartbeats 2000000 in
/-- The full background law, restricted along an injective placement, is exactly
the product law on the placed sites.  This applies to arbitrary score observables
and hence to both point masses and upper-tail indicators. -/
theorem marginal_injective {U V A : Type*}
    [Fintype U] [Fintype V] [Fintype A]
    (ι : V ↪ U) (p : U → A → K)
    (hp : ∀ u, ∑ a, p u a = 1)
    (h : (V → A) → K) :
    (∑ x : U → A, (∏ u, p u (x u)) * h (fun v => x (ι v))) =
    ∑ y : V → A, (∏ v, p (ι v) (y v)) * h y := by
  classical
  let W := {u : U // u ∉ Set.range ι}
  letI : DecidableEq W := Classical.decEq W
  let e : V ⊕ W ≃ U :=
    ((Equiv.ofInjective ι ι.injective).sumCongr (Equiv.refl W)).trans
      (Equiv.Set.sumCompl (Set.range ι))
  have he (v : V) : e (Sum.inl v) = ι v := rfl
  let E : (U → A) ≃ (V ⊕ W → A) :=
    Equiv.arrowCongr e.symm (Equiv.refl A)
  have hE (x : U → A) (u : V ⊕ W) : E x u = x (e u) := rfl
  calc
    _ = ∑ x : V ⊕ W → A,
        (∏ u, p (e u) (x u)) * h (fun v => x (Sum.inl v)) := by
      refine Fintype.sum_equiv E _ _ ?_
      intro x
      simp only [hE, he]
      exact congrArg (fun z : K => z * h (fun v => x (ι v)))
        ((e.prod_comp (fun u => p u (x u))).symm)
    _ = ∑ y : V → A, (∏ v, p (e (Sum.inl v)) (y v)) * h y :=
      marginal_sum_type (fun u => p (e u))
        (fun w => hp (e (Sum.inr w))) h
    _ = _ := by simp only [he]

end

end ConsistentScan
