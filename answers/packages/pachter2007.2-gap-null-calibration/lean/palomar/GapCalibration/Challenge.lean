import Mathlib

set_option autoImplicit false

namespace GapCalibrationChallenge

open scoped BigOperators

noncomputable def increment {E : Type*} (p d : E → ℝ) (γ : ℝ) (e : E) : ℝ :=
  2 * p e - γ * d e

noncomputable def score {E : Type*} (p d : E → ℝ) (γ : ℝ) (A : Finset E) : ℝ :=
  A.sum (increment p d γ)

def InBox (n m : ℕ) (C : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ C, p.1 < n ∧ p.2 < m

def Increasing (C : List (ℕ × ℕ)) : Prop :=
  C.Pairwise fun a b => a.1 < b.1 ∧ a.2 < b.2

def IsSparseBest {E : Type*} (valid : Finset E → Prop) (gain : Finset E → ℝ)
    (chosen : Finset E) : Prop :=
  valid chosen ∧
  ∀ A, valid A → (gain A ≤ gain chosen) ∧ (gain A = gain chosen → chosen.card ≤ A.card)

noncomputable def numberStrictlyLower {X : Type*} [Fintype X]
    (value : X → ℝ) (x : X) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => value j < value x).card

noncomputable def correlatedEmission (a b : Bool) : ℝ :=
  if a = b then 9 / 20 else 1 / 20

noncomputable def splitEmission (a b : Bool) : ℝ :=
  (1 / 2) * (if a = b then 9 / 10 else 1 / 10)


open scoped BigOperators

noncomputable section

theorem positiveSelectedIncrement {E : Type*} [DecidableEq E]
    (valid : Finset E → Prop) (p d : E → ℝ) (γ : ℝ) (chosen : Finset E)
    (hRemove : ∀ S e, valid S → e ∈ S → valid (S.erase e))
    (hBest : IsSparseBest valid (score p d γ) chosen) :
    ∀ e ∈ chosen, 0 < increment p d γ e := by
  sorry

theorem criticalEmptyAlignment {E : Type*} [DecidableEq E]
    (valid : Finset E → Prop) (p d : E → ℝ) (γ : ℝ) (chosen : Finset E)
    (hRemove : ∀ S e, valid S → e ∈ S → valid (S.erase e))
    (hSingle : ∀ e, valid ({e} : Finset E))
    (hBest : IsSparseBest valid (score p d γ) chosen) :
    chosen.Nonempty ↔ ∃ e, 0 < increment p d γ e := by
  sorry

theorem eligibleChainWitness {E : Type*} [DecidableEq E]
    (valid : Finset E → Prop) (p d : E → ℝ) (γ : ℝ) (chosen : Finset E) (k : ℕ)
    (hDown : ∀ A B, A ⊆ B → valid B → valid A)
    (hBest : IsSparseBest valid (score p d γ) chosen)
    (hCount : k ≤ chosen.card) (hGapPositive : ∀ e ∈ chosen, 0 < d e) :
    ∃ chain ⊆ chosen, valid chain ∧ chain.card = k ∧ ∀ e ∈ chain, γ < (2 * p e) / d e := by
  sorry

theorem bottleneckPrefixStep (n m : ℕ) (chain : List (ℕ × ℕ))
    (hInc : Increasing chain) (hBox : InBox (n + 1) (m + 1) chain) :
    InBox n (m + 1) chain ∨ InBox (n + 1) m chain ∨
      ∃ rest, chain = rest ++ [(n, m)] ∧ InBox n m rest := by
  sorry

theorem strictRankOrbitBound {X : Type*} [Fintype X] (value : X → ℝ) (rank : ℕ) :
    ((Finset.univ.filter fun x => rank ≤ numberStrictlyLower value x).card) ≤
      Fintype.card X - rank := by
  classical
  sorry

theorem toleranceBadControls {X : Type*} [Fintype X]
    (value : X → ℝ) (tailRisk : ℝ → ℝ) (α cutoff : ℝ) (rank : ℕ)
    (hAnti : Antitone tailRisk) (hBad : α < tailRisk cutoff)
    (hRank : rank ≤ (Finset.univ.filter fun i => value i ≤ cutoff).card) :
    rank ≤ (Finset.univ.filter fun i => α < tailRisk (value i)).card := by
  classical
  sorry

theorem shiftedNullRisk {X : Type*} [Fintype X]
    (mass target control : X → ℝ) (bound Δ : ℝ)
    (hMass : ∀ x, 0 ≤ mass x) (hNorm : (∑ x, mass x) = 1)
    (hShift : ∀ x, target x ≤ control x + Δ)
    (hControl : (∑ x, mass x * control x) ≤ bound) :
    (∑ x, mass x * target x) ≤ bound + Δ := by
  sorry

theorem correlatedRawAlias (θ : ℝ) (a b : Bool) :
    θ * correlatedEmission a b + (1 - θ) * splitEmission a b = correlatedEmission a b := by
  sorry

theorem indistinguishableRegretFloor (ε q : ℝ) (hε : 0 ≤ ε ∧ ε ≤ 1 / 2)
    (hq : 0 ≤ q ∧ q ≤ 1) :
    1 / 2 - ε ≤ max ((1 - 2 * ε) * q) ((1 - 2 * ε) * (1 - q)) := by
  sorry

theorem nonmonotoneComparison :
    (56 - 10 * (63 / 16 : ℝ)) < (72 - 14 * (63 / 16 : ℝ)) ∧
    (72 - 14 * (65 / 16 : ℝ)) < (56 - 10 * (65 / 16 : ℝ)) := by
  sorry

end

end GapCalibrationChallenge
