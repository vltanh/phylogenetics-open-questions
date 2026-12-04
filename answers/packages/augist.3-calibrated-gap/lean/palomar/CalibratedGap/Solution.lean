import CalibratedGap.Defs

open scoped BigOperators
open CalibratedGap

namespace CalibratedGapChallenge

theorem reference_shift {U : Type} [Fintype U] (s : U) (C : Finset U)
    (hC : C.Nonempty) (v : Score U) :
    gap C hC (relative s v) = gap C hC v := by
  sorry

theorem histogram_convolution {U : Type} [Fintype U] [DecidableEq U]
    (previous step : List (Score U)) (z : Score U) :
    histogram (previous.flatMap fun v => step.map fun w => v + w) z =
      ∑ w ∈ step.toFinset, histogram step w * histogram previous (z - w) := by
  sorry

theorem bank_reuse_variance {Ω : Type} [Fintype Ω] {R : ℕ}
    (hR : 0 < R) (μ p : Ω → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (hnorm : ∑ w, μ w = 1) (hp : ∀ w, p w ∈ Set.Icc (0 : ℝ) 1) :
    let outcomes := Ω × (Fin R → Bool)
    let joint : outcomes → ℝ := fun pair => μ pair.1 *
      ∏ i : Fin R, if pair.2 i then p pair.1 else 1 - p pair.1
    let fraction : outcomes → ℝ := fun pair =>
      (∑ i : Fin R, if pair.2 i then 1 else 0) / (R : ℝ)
    variance joint fraction =
      (∑ w, μ w * p w * (1 - p w)) / (R : ℝ) + variance μ p := by
  sorry

theorem mismatch_gap {L : ℕ} (draw : Fin L → Fin 3) :
    gap ({0} : Finset (Fin 3)) (by simp) (mismatchLoss draw) = tripleGap draw := by
  sorry

theorem triple_mean_monotone {L : ℕ} (before after : Fin L → Row)
    (h : ∀ i, towardNull (before i) (after i))
    (hpositive : ∀ i, 0 < ∑ j, before i j) :
    meanGap after ≤ meanGap before := by
  sorry

theorem orbit_tilt_tail {L : ℕ} (b : Fin L → Row) (x : Fin L → ℝ)
    (f : Fin L → ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, ConditionalBankLaw (b i) (f i))
    (T : (Fin L → Row) → ℝ) (hT : MonotoneEvidence T) (a : ℝ) :
    (∑ w : Ref b, if a ≤ T (refBanks w) then nullLaw x f w else 0) ≤
      (∑ w : Ref b, if a ≤ T (refBanks w) then 1 else 0) /
        (Fintype.card (Ref b) : ℝ) := by
  sorry

theorem exact_permutation_level {L : ℕ} (b : Fin L → Row) (x : Fin L → ℝ)
    (f : Fin L → ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, ConditionalBankLaw (b i) (f i))
    (T : (Fin L → Row) → ℝ) (hT : MonotoneEvidence T)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∑ w : Ref b, if referenceP T w ≤ α then nullLaw x f w else 0) ≤ α := by
  sorry

theorem monte_carlo_permutation_level {L M : ℕ} (b : Fin L → Row)
    (hM : 0 < M) (x : Fin L → ℝ) (f : Fin L → ℕ → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, ConditionalBankLaw (b i) (f i))
    (T : (Fin L → Row) → ℝ) (hT : MonotoneEvidence T)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∑ rep : Fin M → Ref b,
       ∑ w : Ref b, if monteCarloP T w rep ≤ α then nullLaw x f w else 0) /
        (Fintype.card (Fin M → Ref b) : ℝ) ≤ α := by
  sorry

theorem prescribed_kingman_path (ell r : ℕ) (h : 1 ≤ ell) (t : ℝ) (ht : 0 ≤ t) :
    mergerMass ell r t = ∑ j ∈ Finset.Icc ell (ell + r),
      (Real.exp (-t)) ^ kingmanRate j /
        ∏ h ∈ (Finset.Icc ell (ell + r)).erase j,
          ((kingmanRate h : ℝ) - kingmanRate j) := by
  sorry

theorem finite_channel_tail_polynomial {L d : ℕ} {G B : Type}
    [Fintype G] [Fintype B] (q : G → Coeff d) (K : Fin L → G → B → ℚ)
    (T : (Fin L → B) → ℝ) (a : ℝ) :
    ∃ P : Coeff d, ∀ x : Fin d → ℝ,
      eval P x = ∑ w : Fin L → B, if a ≤ T w then
        ∏ i : Fin L, ∑ g : G, (K i g (w i) : ℝ) * eval (q g) x else 0 := by
  sorry

theorem grid_upper_bound {d k : ℕ} (hk : 0 < k) (P : Coeff d)
    (x : Fin d → ℝ) (hx : Cube x) (M : ℝ)
    (hM : ∀ g : Fin d → Fin (k + 1),
      eval P (fun j => ((g j).val : ℝ) / (k : ℝ)) ≤ M) :
    eval P x ≤ M + modulus P / (2 * (k : ℝ)) := by
  sorry

theorem composite_null_level {Ω : Type} [Fintype Ω] (μ T bound : Ω → ℝ)
    (hμ : ∀ w, 0 ≤ μ w) (hnorm : ∑ w, μ w = 1)
    (hbound : ∀ w, tail μ T (T w) ≤ bound w)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∑ w, if bound w ≤ α then μ w else 0) ≤ α := by
  sorry

end CalibratedGapChallenge
