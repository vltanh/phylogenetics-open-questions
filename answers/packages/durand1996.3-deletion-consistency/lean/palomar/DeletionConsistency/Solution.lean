import Mathlib

namespace DeletionConsistencyChallenge

open scoped BigOperators ENNReal
open MeasureTheory Filter

noncomputable section

abbrev Mask (L : ℕ) := Finset (Fin L)
abbrev Rows (α : Type) (k : ℕ) := Fin k → List α

def observe {α : Type} {L : ℕ} (word : Fin L → α) (s : Mask L) : List α :=
  ((List.finRange L).filter (fun j => decide (j ∈ s))).map word

def origin {L : ℕ} (s : Mask L) (i : ℕ) : Option (Fin L) :=
  ((List.finRange L).filter (fun j => decide (j ∈ s)))[i]?

def fiberMass {α : Type} [DecidableEq α] {L : ℕ}
    (word : Fin L → α) (p : Mask L → ℝ) (x : List α) : ℝ :=
  ∑ s, if observe word s = x then p s else 0

def siteMass {α : Type} [DecidableEq α] {L : ℕ} (word : Fin L → α)
    (p : Mask L → ℝ) (x : List α) (j : ℕ) (t : Fin L) : ℝ :=
  (∑ s, if observe word s = x ∧ origin s j = some t then p s else 0) /
    fiberMass word p x

def collision {L : ℕ} (q : Fin L → ℝ) : ℝ := ∑ t, (q t) ^ 2

def risk {L : ℕ} (q : Fin L → ℝ) : ℝ :=
  min (collision q) (1 - collision q)

def supportedInjective {α : Type} {L : ℕ}
    (word : Fin L → α) (p : Mask L → ℝ) : Prop :=
  ∀ s t, 0 < p s → 0 < p t → observe word s = observe word t → s = t

theorem all_masks_injective_iff {α : Type} {L : ℕ} (word : Fin L → α) :
    Function.Injective (observe word) ↔ Function.Injective word := by
  sorry

theorem ambiguous_site_risk {α : Type} [DecidableEq α] {L : ℕ}
    (word : Fin L → α) (p : Mask L → ℝ) (hp : ∀ s, 0 ≤ p s)
    (x : List α) (j : ℕ) (hj : j < x.length)
    (s t : Mask L) (hs : 0 < p s) (ht : 0 < p t)
    (hxs : observe word s = x) (hxt : observe word t = x)
    (different : origin s j ≠ origin t j) :
    0 < fiberMass word p x ∧ 0 < risk (siteMass word p x j) := by
  sorry

def pairErrors {L m : ℕ} (prediction : Fin m → Fin m → Bool)
    (indices : Fin m → Fin L) : ℕ :=
  ∑ i, ∑ j, if i < j ∧ prediction i j ≠ decide (indices i = indices j) then 1 else 0

def iidMass {L m : ℕ} (q : Fin L → ℝ) (indices : Fin m → Fin L) : ℝ :=
  ∏ i, q (indices i)

theorem finite_bayes_risk {L m : ℕ} (q : Fin L → ℝ)
    (nonneg : ∀ t, 0 ≤ q t) (total : ∑ t, q t = 1)
    (prediction : Fin m → Fin m → Bool) :
    risk q * (m.choose 2 : ℝ) ≤
      ∑ indices : (Fin m → Fin L), iidMass q indices * pairErrors prediction indices := by
  sorry

theorem finite_bounded_differences_tail {L m : ℕ} (q : Fin L → ℝ)
    (nonneg : ∀ t, 0 ≤ q t) (total : ∑ t, q t = 1)
    (prediction : Fin m → Fin m → Bool) (hm : 2 ≤ m) (eta : ℝ) (heta : 0 < eta) :
    (∑ indices : (Fin m → Fin L),
      if (pairErrors prediction indices : ℝ) < (risk q - eta) * (m.choose 2 : ℝ)
      then iidMass q indices else 0) ≤ Real.exp (-(eta ^ 2 * (m : ℝ) / 2)) := by
  sorry

abbrev Residue {α : Type} {k : ℕ} (x : Rows α k) :=
  Σ r : Fin k, Fin (x r).length

abbrev Pairs {α : Type} {k : ℕ} (x : Rows α k) :=
  Finset (Residue x × Residue x)

structure Display {α : Type} {k : ℕ} (x : Rows α k) where
  width : ℕ
  column : Residue x → Fin width
  ordered : ∀ r (i j : Fin (x r).length), i < j → column ⟨r, i⟩ < column ⟨r, j⟩
  onto : Function.Surjective column

def homology {α : Type} {k : ℕ} {x : Rows α k} (a : Display x) : Pairs x :=
  Finset.univ.filter (fun uv => uv.1.1 < uv.2.1 ∧ a.column uv.1 = a.column uv.2)

def observedRows {α : Type} {L k : ℕ} (word : Fin L → α) (s : Fin k → Mask L) :
    Rows α k := fun r => observe word (s r)

def truth {α : Type} {L k : ℕ} (word : Fin L → α) (s : Fin k → Mask L) :
    Pairs (observedRows word s) :=
  Finset.univ.filter (fun uv => uv.1.1 < uv.2.1 ∧
    origin (s uv.1.1) uv.1.2.val = origin (s uv.2.1) uv.2.2.val)

def mistakes {α : Type} {k : ℕ} {x : Rows α k} (H Hstar : Pairs x) : ℕ :=
  (H \ Hstar).card + (Hstar \ H).card

def normalizedError {α : Type} {k : ℕ} {x : Rows α k} (H Hstar : Pairs x) : ℝ :=
  (mistakes H Hstar : ℝ) / (k.choose 2 : ℝ)

def signedScore {α : Type} {k : ℕ} {x : Rows α k} (H Hstar : Pairs x) : ℤ :=
  ∑ pair ∈ H, if pair ∈ Hstar then 1 else -1

theorem finite_true_display {α : Type} {L k : ℕ} (word : Fin L → α)
    (s : Fin k → Mask L) :
    ∃ a : Display (observedRows word s), homology a = truth word s := by
  sorry

theorem signed_score_gap {α : Type} {k : ℕ} {x : Rows α k} (H Hstar : Pairs x) :
    (Hstar.card : ℤ) - signedScore H Hstar = (mistakes H Hstar : ℤ) := by
  sorry

def powerScore {α : Type} {k : ℕ} {x : Rows α k} (scale : ℕ)
    (H Hstar : Pairs x) : ℝ :=
  Real.exp (Real.log 2 * (scale : ℝ) * (signedScore H Hstar : ℝ))

theorem fixed_factor_bound {α : Type} {k : ℕ} {x : Rows α k} (H Hstar : Pairs x)
    (scale : ℕ) (hscale : 0 < scale) (epsilon : ℝ) (he : 0 < epsilon) (hlt : epsilon < 1)
    (hnear : (1 - epsilon) * powerScore scale Hstar Hstar ≤ powerScore scale H Hstar) :
    (mistakes H Hstar : ℝ) ≤
      Real.log (1 / (1 - epsilon)) / (Real.log 2 * (scale : ℝ)) := by
  sorry

theorem full_row_display_unique {α : Type} {L k : ℕ} (word : Fin L → α)
    (s : Fin k → Mask L) (a b : Display (observedRows word s))
    (full : ∃ r, s r = Finset.univ)
    (ha : homology a = truth word s) (hb : homology b = truth word s) :
    a = b := by
  sorry

theorem split_removes_cross_pairs {α : Type} {L k : ℕ} (word : Fin L → α)
    (s : Fin k → Mask L) (left : Finset (Fin k)) :
    ∃ a : Display (observedRows word s),
      homology a = (truth word s).filter
        (fun uv => (uv.1.1 ∈ left ↔ uv.2.1 ∈ left)) ∧
      mistakes (homology a) (truth word s) =
        ∑ t : Fin L,
          (left.filter (fun r => t ∈ s r)).card *
          ((Finset.univ \ left).filter (fun r => t ∈ s r)).card := by
  sorry

structure IIDDeletion (Ω : Type) [MeasurableSpace Ω] (L : ℕ) where
  law : Mask L → ℝ
  nonnegative : ∀ s, 0 ≤ law s
  normalized : ∑ s, law s = 1
  P : Measure Ω
  probability : IsProbabilityMeasure P
  rows : ℕ → Ω → Mask L
  measurableRows : ∀ i s, MeasurableSet {ω | rows i ω = s}
  iidCylinder : ∀ k (s : Fin k → Mask L),
    P {ω | ∀ i, rows i.val ω = s i} = ENNReal.ofReal (∏ i, law (s i))

def prefixMasks {Ω : Type} [MeasurableSpace Ω] {L : ℕ}
    (M : IIDDeletion Ω L) (k : ℕ) (ω : Ω) : Fin k → Mask L :=
  fun i => M.rows i.val ω

def estimatorError {Ω α : Type} [MeasurableSpace Ω] {L : ℕ}
    (M : IIDDeletion Ω L) (word : Fin L → α)
    (estimate : ∀ k (x : Rows α k), Pairs x) (k : ℕ) (ω : Ω) : ℝ :=
  let s := prefixMasks M k ω
  normalizedError (estimate k (observedRows word s)) (truth word s)

theorem ambiguous_almost_sure_lower_bound {Ω α : Type} [MeasurableSpace Ω]
    [DecidableEq α] {L : ℕ} (M : IIDDeletion Ω L) (word : Fin L → α)
    (x : List α) (j : ℕ) (hj : j < x.length) (s t : Mask L)
    (hs : 0 < M.law s) (ht : 0 < M.law t)
    (hxs : observe word s = x) (hxt : observe word t = x)
    (different : origin s j ≠ origin t j)
    (estimate : ∀ k (data : Rows α k), Pairs data) :
    ∀ᵐ ω ∂M.P, (fiberMass word M.law x)^2 * risk (siteMass word M.law x j) ≤
      Filter.liminf (fun k => estimatorError M word estimate k ω) Filter.atTop := by
  sorry

theorem eventually_full_row {Ω : Type} [MeasurableSpace Ω] {L : ℕ}
    (M : IIDDeletion Ω L) (full : 0 < M.law Finset.univ) :
    ∀ᵐ ω ∂M.P, ∀ᶠ k in Filter.atTop,
      ∃ r : Fin k, prefixMasks M k ω r = Finset.univ := by
  sorry

def additiveScore {α : Type} {L k : ℕ} {x : Rows α k} (H Hstar : Pairs x) : ℝ :=
  1 + (L : ℝ) * (k.choose 2 : ℝ) + (signedScore H Hstar : ℝ)

theorem amplified_full_row_has_unique_near_optimum {Ω α : Type} [MeasurableSpace Ω]
    {L : ℕ} (M : IIDDeletion Ω L) (word : Fin L → α)
    (identifiable : supportedInjective word M.law) (full : 0 < M.law Finset.univ)
    (epsilon : ℝ) (he : 0 < epsilon) (hlt : epsilon < 1) :
    ∀ᵐ ω ∂M.P, ∀ᶠ k in Filter.atTop,
      let s := prefixMasks M k ω
      let Hstar := truth word s
      ∃ b : Display (observedRows word s), homology b = Hstar ∧
        ∀ a : Display (observedRows word s),
          (1 - epsilon) * powerScore k Hstar Hstar ≤ powerScore k (homology a) Hstar →
          a = b := by
  sorry

theorem additive_near_optima_have_persistent_error {Ω α : Type} [MeasurableSpace Ω]
    {L : ℕ} (hL : 0 < L) (M : IIDDeletion Ω L) (word : Fin L → α)
    (identifiable : supportedInjective word M.law) (full : 0 < M.law Finset.univ)
    (epsilon : ℝ) (he : 0 < epsilon) (hlt : epsilon < 1) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ᵐ ω ∂M.P, ∀ᶠ k in Filter.atTop,
        let s := prefixMasks M k ω
        let Hstar := truth word s
        ∃ a : Display (observedRows word s),
          (1 - epsilon) * additiveScore (L := L) Hstar Hstar ≤
            additiveScore (L := L) (homology a) Hstar ∧
          eta ≤ normalizedError (homology a) Hstar := by
  sorry

end

end DeletionConsistencyChallenge
