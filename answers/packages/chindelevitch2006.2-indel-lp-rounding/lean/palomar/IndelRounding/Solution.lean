module

public import IndelRounding.Main

@[expose] public section

namespace IndelRoundingChallenge

open IndelRounding

/-- Literal Table 1 cannot encode a heterogeneous observed column. -/
theorem printed_infeasible (P : Instance) (i : Site P.width) (hi : RealSite i)
    (a b : Fin P.tree.order) (ha : P.tree.Leaf a) (hb : P.tree.Leaf b)
    (hd : P.observations a i ≠ P.observations b i) :
    ¬ ∃ Q : Fractional P, Q.Printed := by
  exact IndelRounding.printed_infeasible P i hi a b ha hb hd

/-- Lemma 1, the anchor-interval capacity bound, up to a given column. -/
theorem anchor_bound (P : Instance) (Q : Fractional P) (hQ : Q.Corrected)
    (e : Fin P.tree.order × Fin P.tree.order) (he : e ∈ P.tree.edges)
    (a i : Site P.width) (hBefore : a < i)
    (hA : P.Forced a e.1) (hB : P.Forced a e.2) :
    |Q.x e.1 i - Q.x e.2 i| ≤ Q.u e false i + Q.u e true i ∧
      Q.u e false i + Q.u e true i ≤
        ∑ j ∈ (Finset.univ.filter fun j : Site P.width => a < j ∧ j ≤ i),
          (Q.w e false j + Q.w e true j) := by
  exact IndelRounding.anchor_bound P Q hQ e he a i hBefore hA hB

/-- Theorem 2, the bound from threshold rounding with asymmetric affine costs. -/
theorem threshold_bound (P : Instance) (hL : 0 < P.width)
    (Q : Fractional P) (hQ : Q.Corrected) :
    ∃ B : Extension P, Admissible P B ∧ ConnectedPresence P B ∧
      extensionCost P B ≤ (P.width : ℝ) * Q.objective := by
  exact IndelRounding.threshold_bound P hL Q hQ

/-- Theorem 3, weighted symmetric opening-only indels. -/
theorem opening_only_bound (P : Instance) (hS : Symmetric P) (hB : OpeningOnly P)
    (Q : Fractional P) (hQ : Q.Corrected) :
    ∃ B : Extension P, Admissible P B ∧ ConnectedPresence P B ∧
      extensionCost P B ≤ 2 * harmonic (demands P) * Q.objective := by
  exact IndelRounding.opening_only_bound P hS hB Q hQ

/-- Theorem 3, weighted symmetric affine indels. -/
theorem symmetric_affine_bound (P : Instance) (hS : Symmetric P)
    (Q : Fractional P) (hQ : Q.Corrected) :
    ∃ B : Extension P, Admissible P B ∧ ConnectedPresence P B ∧
      extensionCost P B ≤ (2 + Real.sqrt (P.width : ℝ)) * harmonic (demands P) *
        Q.objective := by
  exact IndelRounding.symmetric_affine_bound P hS Q hQ

/-- The data for the three-leaf construction define an instance. -/
theorem gap_star_exists (copies : ℕ) (hCopies : 0 < copies) :
    ∃ P : Instance, RepeatedGapStar P copies := by
  exact IndelRounding.gap_star_exists copies hCopies

/-- Section 3, a fractional witness of cost 7/2 against integral optimum 4. -/
theorem gap_star (P : Instance) (hP : GapStar P) :
    (∃ Q : Fractional P, Q.Corrected ∧ Q.objective = 7 / 2) ∧
      (∃ B : Extension P, Admissible P B ∧ extensionCost P B = 4) ∧
      ∀ B : Extension P, Admissible P B → 4 ≤ extensionCost P B := by
  exact IndelRounding.gap_star P hP

/-- Section 3, copies separated by forced anchors amplify the additive gap. -/
theorem repeated_gap_star (P : Instance) (copies : ℕ) (hCopies : 0 < copies)
    (hP : RepeatedGapStar P copies) :
    (∃ Q : Fractional P, Q.Corrected ∧ Q.objective = (copies : ℝ) * (7 / 2)) ∧
      (∃ B : Extension P, Admissible P B ∧ extensionCost P B = 4 * (copies : ℝ)) ∧
      ∀ B : Extension P, Admissible P B → 4 * (copies : ℝ) ≤ extensionCost P B := by
  exact IndelRounding.repeated_gap_star P copies hCopies hP

end IndelRoundingChallenge
