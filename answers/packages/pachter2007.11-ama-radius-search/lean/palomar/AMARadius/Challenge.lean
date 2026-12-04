import Mathlib

set_option autoImplicit false

namespace AMARadiusChallenge

open scoped BigOperators

abbrev Labeling {C : Type*} (L : C → Type*) := (c : C) → L c

noncomputable def changed {C : Type*} [Fintype C] {L : C → Type*}
    (a b : Labeling L) : Finset C := by
  classical
  exact Finset.univ.filter fun c => a c ≠ b c

noncomputable def distance {C : Type*} [Fintype C] {L : C → Type*}
    (a b : Labeling L) : ℕ :=
  (changed a b).card

noncomputable def risk {C : Type*} [Fintype C] {L : C → Type*}
    (p : (c : C) → L c → ℝ) (a : Labeling L) : ℝ :=
  ∑ c, (1 - p c (a c))

def LowerFor {E : Type*} [Fintype E] {P : E → Type*}
    (spend : (e : E) → P e → ℕ) (loss : (e : E) → P e → ℝ) (budget : ℕ) (h : ℝ) : Prop :=
  ∀ q : Labeling P, (∑ e, spend e (q e)) ≤ budget → h ≤ ∑ e, loss e (q e)


open scoped BigOperators

theorem expectedTriangle {C : Type*} [Fintype C] {L : C → Type*} [∀ c, Fintype (L c)]
    (p : (c : C) → L c → ℝ) (a b : Labeling L)
    (hNonneg : ∀ c z, 0 ≤ p c z) (hNorm : ∀ c, (∑ z, p c z) = 1) :
    (distance a b : ℝ) ≤ risk p a + risk p b := by
  sorry

theorem riskDifference {C : Type*} [Fintype C] {L : C → Type*}
    (p : (c : C) → L c → ℝ) (a b : Labeling L) :
    risk p b - risk p a = ∑ c ∈ changed a b, (p c (a c) - p c (b c)) := by
  sorry

theorem smallestMarginSum {C : Type*} [Fintype C]
    (margin : C → ℝ) (ordered : List ℝ) (s : Finset C)
    (hSorted : ordered.Pairwise (fun a b => a ≤ b))
    (hAll : ordered.Perm ((Finset.univ.toList : List C).map margin)) :
    (ordered.take s.card).sum ≤ ∑ c ∈ s, margin c := by
  sorry

theorem marginRadius {C : Type*} [Fintype C] {L : C → Type*} [∀ c, Fintype (L c)]
    (p : (c : C) → L c → ℝ) (a b : Labeling L) (margin : C → ℝ) (ordered : List ℝ)
    (hNonneg : ∀ c z, 0 ≤ p c z) (hNorm : ∀ c, (∑ z, p c z) = 1)
    (hMargin : ∀ c z, z ≠ a c → margin c ≤ p c (a c) - p c z)
    (hSorted : ordered.Pairwise (fun x y => x ≤ y))
    (hAll : ordered.Perm ((Finset.univ.toList : List C).map margin))
    (hBetter : risk p b ≤ risk p a) :
    (distance a b : ℝ) ≤ 2 * risk p a ∧ (ordered.take (distance a b)).sum ≤ 0 := by
  sorry

theorem insideOutsideCertificate {X : Type*} (loss : X → ℝ) (inside : X → Prop)
    (lowerIn lowerOut : ℝ) (hIn : ∀ x, inside x → lowerIn ≤ loss x)
    (hOut : ∀ x, ¬ inside x → lowerOut ≤ loss x) :
    ∀ x, min lowerIn lowerOut ≤ loss x := by
  sorry

theorem suffixAdmissible {E : Type*} [Fintype E] {P : E → Type*}
    (spend : (e : E) → P e → ℕ) (loss : (e : E) → P e → ℝ)
    (budget : ℕ) (h actualLoss : ℝ) (q : Labeling P)
    (hLower : LowerFor spend loss budget h)
    (hBudget : (∑ e, spend e (q e)) ≤ budget)
    (hLoss : actualLoss = ∑ e, loss e (q e)) :
    h ≤ actualLoss := by
  sorry

theorem suffixConsistent {E : Type*} [Fintype E] {P Q : E → Type*}
    (spend : (e : E) → P e → ℕ) (loss : (e : E) → P e → ℝ)
    (tailSpend : (e : E) → Q e → ℕ) (tailLoss : (e : E) → Q e → ℝ)
    (prepend : (e : E) → Q e → P e) (stepSpend : E → ℕ) (stepLoss : E → ℝ)
    (budget : ℕ) (h h' : ℝ) (tail : Labeling Q)
    (hLower : LowerFor spend loss budget h)
    (hBudget : (∑ e, stepSpend e) + (∑ e, tailSpend e (tail e)) ≤ budget)
    (hChild : h' = ∑ e, tailLoss e (tail e))
    (hAddSpend : ∀ e q, spend e (prepend e q) = stepSpend e + tailSpend e q)
    (hAddLoss : ∀ e q, loss e (prepend e q) = stepLoss e + tailLoss e q) :
    h ≤ (∑ e, stepLoss e) + h' := by
  sorry

end AMARadiusChallenge
