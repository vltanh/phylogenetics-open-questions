module
public import FixedTaxonLikelihood.Rank
public import FixedTaxonLikelihood.Sample

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

/-- `thm:fixed` Separated log intervals identify cube winners and tied representatives. -/
theorem interval_winner {d m : ℕ} (p : Factors d m) (c : Counts m)
    (observed : ∀ s, 0 < c s)
    (nonnegative : ∀ x ∈ cube d, ∀ s, 0 ≤ probability p x s)
    (x₀ : Parameters d) (hx₀ : x₀ ∈ cube d) (positive : ∀ s, 0 < probability p x₀ s)
    (samples : (Fin d → Coord) → Finset (Parameters d)) (hs : Sampled p c samples)
    (tag : Fin d → Coord) (z : Parameters d) (hz : z ∈ samples tag)
    (l u gap : Parameters d → ℝ)
    (width : ∀ τ w, w ∈ samples τ → u w - l w < gap w)
    (interval : ∀ τ w, w ∈ samples τ →
      logLikelihood p c w - logLikelihood p c z ∈ Set.Icc (l w) (u w))
    (separation : ∀ τ w, w ∈ samples τ → logLikelihood p c w ≠ logLikelihood p c z →
      gap w ≤ |logLikelihood p c w - logLikelihood p c z|) :
    ((∀ y ∈ cube d, likelihood p c y ≤ likelihood p c z) ↔
      ∀ τ w, w ∈ samples τ → l w ≤ 0) ∧
    (∀ τ w, w ∈ samples τ → (likelihood p c w = likelihood p c z ↔ l w ≤ 0 ∧ 0 ≤ u w)) := by
  have cmp (τ) (w) (hw : w ∈ samples τ) :=
    compare_interval p c p c w z (hs.1 τ w hw).2.1 (hs.1 tag z hz).2.1
      (l w) (u w) (gap w) (width τ w hw) (interval τ w hw) (separation τ w hw)
  refine ⟨?_, fun τ w hw => (cmp τ w hw).2.1⟩
  constructor
  · intro h τ w hw
    exact le_of_not_gt fun hlt => (not_lt_of_ge (h w (face_cube (hs.1 τ w hw).1)))
      ((cmp τ w hw).2.2.mpr hlt)
  · intro h y hy
    obtain ⟨τ,w,hw,_,best⟩ :=
      samples_maximize p c observed nonnegative x₀ hx₀ positive samples hs
    exact (best y hy).trans (le_of_not_gt fun hlt =>
      (not_lt_of_ge (h τ w hw)) ((cmp τ w hw).2.2.mp hlt))

end FixedTaxonLikelihoodProof
