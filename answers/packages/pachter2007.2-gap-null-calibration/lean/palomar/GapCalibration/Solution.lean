import GapCalibration.Defs

set_option autoImplicit false

namespace GapCalibrationChallenge

open GapCalibration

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
