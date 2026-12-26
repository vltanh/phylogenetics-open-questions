module
public import IndelRounding.Cover

public section

namespace IndelRoundingChallenge
open IndelRounding MeasureTheory
open scoped ENNReal

theorem printed_infeasible (P : Instance) (i : Site P.width) (hi : RealSite i)
    (a b : Fin P.tree.order) (ha : P.tree.Leaf a) (hb : P.tree.Leaf b)
    (hd : P.observations a i ≠ P.observations b i) :
    ¬ ∃ Q : Fractional P, Q.Printed := by
  exact IndelRounding.printed_infeasible P i hi a b ha hb hd

theorem anchor_bound (P : Instance) (Q : Fractional P) (hQ : Q.Corrected)
    (e : Fin P.tree.order × Fin P.tree.order) (he : e ∈ P.tree.edges)
    (a i : Site P.width) (hBefore : a < i)
    (hA : P.Forced a e.1) (hB : P.Forced a e.2) :
    |Q.x e.1 i - Q.x e.2 i| ≤ Q.u e false i + Q.u e true i ∧
      Q.u e false i + Q.u e true i ≤
        ∑ j ∈ (Finset.univ.filter fun j : Site P.width => a < j ∧ j ≤ i),
          (Q.w e false j + Q.w e true j) := by
  exact IndelRounding.anchor_bound P Q hQ e he a i hBefore hA hB

theorem mismatch_upper_cost (P : Instance) (B : Extension P) :
    extensionCost P B ≤ mismatchUpperCost P B := by
  exact IndelRounding.mismatch_upper_cost P B

theorem shared_threshold_mismatch_mass (x y : ℝ) :
    (MeasureTheory.volume {t : ℝ | x < t ∧ t ≤ y}).toReal = max (y-x) 0 := by
  exact IndelRounding.shared_threshold_mismatch_mass x y

theorem asymmetric_affine_charge (P : Instance) (hL : 0 < P.width)
    (Q : Fractional P) (hQ : Q.Corrected) :
    fractionalMismatchCharge Q ≤ (P.width : ℝ) * Q.objective := by
  exact IndelRounding.asymmetric_affine_charge P hL Q hQ

theorem threshold_cost_expectation (P : Instance) (Q : Fractional P) (hQ : Q.Base) :
    let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    Integrable (fun t : ℝ => mismatchUpperCost P (thresholdAssignment Q t)) μ ∧
      (∫ t : ℝ, mismatchUpperCost P (thresholdAssignment Q t) ∂μ) ≤ fractionalMismatchCharge Q := by
  exact IndelRounding.threshold_cost_expectation P Q hQ

theorem finite_threshold_bound (P : Instance) (hL : 0 < P.width)
    (Q : Fractional P) (hQ : Q.Corrected) :
    ∃ t ∈ thresholdLevels Q, Admissible P (thresholdAssignment Q t) ∧
      extensionCost P (thresholdAssignment Q t) ≤ (P.width : ℝ) * Q.objective := by
  exact IndelRounding.finite_threshold_bound P hL Q hQ

theorem symmetric_interval_prices (a b m : ℝ) (hm : 0 ≤ m) :
    (a * Real.sqrt m ≤ b → 2*b + m*a ≤ (2 + Real.sqrt m)*b) ∧
      (b < a * Real.sqrt m → a+b ≤ (1 + Real.sqrt m)*a) := by
  exact IndelRounding.symmetric_interval_prices a b m hm

theorem weighted_cover_step {S D : Type*} (choices : Finset S) (remaining : Finset D)
    (hne : remaining.Nonempty) (covers : S → D → Bool) (price weight : S → ℝ)
    (hp : ∀ s ∈ choices, 0 ≤ price s) (hw : ∀ s ∈ choices, 0 ≤ weight s)
    (hcover : ∀ d ∈ remaining, 1 ≤ ∑ s ∈ choices.filter (fun s => covers s d = true), weight s) :
    ∃ s ∈ choices, 0 < (remaining.filter (fun d => covers s d = true)).card ∧
      price s / ((remaining.filter (fun d => covers s d = true)).card : ℝ) ≤
        (∑ s ∈ choices, price s * weight s) / (remaining.card : ℝ) := by
  exact IndelRounding.weighted_cover_step choices remaining hne covers price weight hp hw hcover

theorem star_opening_lower (p q r I D₁ D₂ D₃ : ℝ)
    (hI : 3-p-q-r ≤ I) (hD : 1 ≤ D₁) (hpr : p+r ≤ D₁) (hqr : q+r ≤ D₁)
    (hp : p ≤ D₂) (hr₂ : r ≤ D₂) (hq : q ≤ D₃) (hr₃ : r ≤ D₃) :
    7 / 2 ≤ I + D₁ + D₂ + D₃ := by
  exact IndelRounding.star_opening_lower p q r I D₁ D₂ D₃ hI hD hpr hqr hp hr₂ hq hr₃

end IndelRoundingChallenge
