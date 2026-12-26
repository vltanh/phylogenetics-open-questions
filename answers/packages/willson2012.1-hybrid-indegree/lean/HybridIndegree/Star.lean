module

public import HybridIndegree.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HybridIndegree

open Finset

variable {ι : Type*} [Fintype ι]

namespace StarParameters

variable (P : StarParameters ι)

/-- Equality of all observed distances is equivalent to equality of the
pendant-path sums, inherited stem products, and hybrid terminal length.
Distances between different parent witnesses are sums of rootWitness values. -/
theorem observe_eq_iff (Q : StarParameters ι) : P.observe = Q.observe ↔
    P.tip = Q.tip ∧
    (∀ i, P.stem i + P.pendant i = Q.stem i + Q.pendant i) ∧
    (∀ i, P.probability i * P.stem i = Q.probability i * Q.stem i) := by
  constructor
  · intro he
    have hroot : P.tip + ∑ j, P.probability j * P.stem j =
        Q.tip + ∑ j, Q.probability j * Q.stem j := congrArg StarData.rootHybrid he
    have hw : ∀ i, P.stem i + P.pendant i = Q.stem i + Q.pendant i := by
      intro i
      exact congrArg (fun D : StarData ι => D.rootWitness i) he
    have hprod : ∀ i, P.probability i * P.stem i = Q.probability i * Q.stem i := by
      intro i
      have hi := congrArg (fun D : StarData ι => D.witnessHybrid i) he
      change P.stem i + P.pendant i + (P.tip + ∑ j, P.probability j * P.stem j) -
          2 * P.probability i * P.stem i =
        Q.stem i + Q.pendant i + (Q.tip + ∑ j, Q.probability j * Q.stem j) -
          2 * Q.probability i * Q.stem i at hi
      have := hw i
      linarith
    have hsum : (∑ i, P.probability i * P.stem i) = ∑ i, Q.probability i * Q.stem i :=
      Finset.sum_congr rfl (fun i _ => hprod i)
    exact ⟨by linarith, hw, hprod⟩
  · rintro ⟨ht, hw, hprod⟩
    have hsum : (∑ i, P.probability i * P.stem i) = ∑ i, Q.probability i * Q.stem i :=
      Finset.sum_congr rfl (fun i _ => hprod i)
    have hroot : (fun i => P.stem i + P.pendant i) = fun i => Q.stem i + Q.pendant i :=
      funext hw
    have hcross : (fun i => P.stem i + P.pendant i +
        (P.tip + ∑ j, P.probability j * P.stem j) - 2 * P.probability i * P.stem i) =
        fun i => Q.stem i + Q.pendant i +
        (Q.tip + ∑ j, Q.probability j * Q.stem j) - 2 * Q.probability i * Q.stem i := by
      funext i
      rw [hw i, ht, hsum]
      have := hprod i
      linarith
    simp only [observe]
    congr

theorem observe_reweight (β : ι → ℝ) (hβ : ∀ i, β i ≠ 0) :
    (P.reweight β).observe = P.observe := by
  apply ((P.reweight β).observe_eq_iff P).2
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    simp only [reweight]
    ring
  · intro i
    simp only [reweight]
    exact mul_div_cancel₀ _ (hβ i)

/-- Every point of a fiber is obtained by reweighting the parent probabilities. -/
theorem fiber_reweight (Q : StarParameters ι) (hQ : ∀ i, Q.probability i ≠ 0)
    (he : Q.observe = P.observe) : Q = P.reweight Q.probability := by
  obtain ⟨ht, hw, hprod⟩ := (Q.observe_eq_iff P).1 he
  have hs : Q.stem = fun i => P.probability i * P.stem i / Q.probability i := by
    funext i
    apply (eq_div_iff (hQ i)).2
    nlinarith [hprod i]
  have hp : Q.pendant = fun i => P.stem i + P.pendant i -
      P.probability i * P.stem i / Q.probability i := by
    funext i
    have hsi := congrFun hs i
    linarith [hw i]
  cases Q
  simp only [reweight] at *
  congr

/-- The complete positive fiber is the open simplex cut out by these lower
bounds. This also specifies exactly which changed probabilities are admissible. -/
theorem positive_reweight_iff (hP : P.Positive) (β : ι → ℝ)
    (hβ : ∀ i, 0 < β i) (hsum : ∑ i, β i = 1) :
    (P.reweight β).Positive ↔
      ∀ i, P.probability i * P.stem i / (P.stem i + P.pendant i) < β i := by
  constructor
  · intro hnew i
    have hden := add_pos (hP.stem i) (hP.pendant i)
    have hp := hnew.pendant i
    change 0 < P.stem i + P.pendant i - P.probability i * P.stem i / β i at hp
    have hratio : P.probability i * P.stem i / β i < P.stem i + P.pendant i := by linarith
    apply (div_lt_iff₀ hden).2
    have := (div_lt_iff₀ (hβ i)).1 hratio
    nlinarith
  · intro hbound
    refine ⟨hβ, hsum, ?_, ?_, hP.tip⟩
    · intro i
      exact div_pos (mul_pos (hP.probability i) (hP.stem i)) (hβ i)
    · intro i
      have hden := add_pos (hP.stem i) (hP.pendant i)
      have hprod := (div_lt_iff₀ hden).1 (hbound i)
      have hratio : P.probability i * P.stem i / β i < P.stem i + P.pendant i :=
        (div_lt_iff₀ (hβ i)).2 (by nlinarith)
      change 0 < P.stem i + P.pendant i - P.probability i * P.stem i / β i
      linarith

end StarParameters

end HybridIndegree
