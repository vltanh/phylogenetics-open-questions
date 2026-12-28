module

public import QuartetReplication.Counts
public import QuartetReplication.Selection
public import QuartetReplication.Distance

@[expose] public section

open Finset Real
open scoped Classical

namespace QuartetReplication

variable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]

omit finiteΩ in
theorem exclusion (w : I → ℝ) (Y : I → Ω → K) (a r : I → K → ℝ) (h : List Ω)
    (q : List Ω → I → K → ℝ) (b penalty : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i x, 0 ≤ a i x) (has : ∀ i, ∑ x, a i x = 1)
    (hr : ∀ i x, 0 < r i x) (hrs : ∀ i, ∑ x, r i x = 1)
    (he : ∀ i x, tally Y i x h = h.length * a i x)
    (regret : fitScore w Y a h ≤ predictionScore w Y q h + penalty)
    (gap : b + penalty ≤ h.length * ∑ i, w i * ∑ x, (a i x - r i x)^2 / 4) :
    b ≤ predictionScore w Y q h - fitScore w Y r h := by
  have k := mul_le_mul_of_nonneg_left (empirical_gap w a r hw ha has hr hrs)
    (Nat.cast_nonneg (α := ℝ) h.length)
  rw [mul_sub, ← fit_frequencies w Y a a h he, ← fit_frequencies w Y a r h he] at k
  linarith only [gap, k, regret]

omit finiteΩ in
theorem reject_ranks (w : I → ℝ) (Y : I → Ω → K) (a : I → K → ℝ) (h : List Ω)
    (q : List Ω → I → K → ℝ) (b penalty : ℝ)
    (family : ℕ → (I → K → ℝ) → Prop) (cap d : ℕ) (hd : d ≤ cap)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i x, 0 ≤ a i x) (has : ∀ i, ∑ x, a i x = 1)
    (he : ∀ i x, tally Y i x h = h.length * a i x)
    (regret : fitScore w Y a h ≤ predictionScore w Y q h + penalty)
    (sep : ∀ j < d, ∀ r, family j r → (∀ i x, 0 < r i x) ∧ (∀ i, ∑ x, r i x = 1) ∧
      b + penalty ≤ h.length * ∑ i, w i * ∑ x, (a i x - r i x)^2 / 4) :
    d ≤ selectRank cap (accepted family w Y q b h) := by
  refine selection_lower _ _ _ hd ?_
  rintro j hj ⟨r,mem,lt⟩
  obtain ⟨hr,hrs,gap⟩ := sep j hj r mem
  exact (exclusion w Y a r h q b penalty hw ha has hr hrs he regret gap).not_gt lt

end QuartetReplication
