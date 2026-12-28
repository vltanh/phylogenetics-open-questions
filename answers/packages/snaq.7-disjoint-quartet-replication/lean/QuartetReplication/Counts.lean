module

public import QuartetReplication.Decision

@[expose] public section

open Finset Real
open scoped Classical

namespace QuartetReplication

variable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]

omit finiteΩ in
theorem fit_grouped (w : I → ℝ) (Y : I → Ω → K) (r : I → K → ℝ) (h : List Ω) :
    fitScore w Y r h = ∑ i, w i * ∑ x, tally Y i x h * log (r i x) := by
  induction h with
  | nil => simp [fitScore, tally]
  | cons ω h ih =>
    simp only [fitScore, ih, tally, add_mul, sum_add_distrib, mul_add]
    simp [ite_mul]

omit finiteΩ in
theorem fit_frequencies (w : I → ℝ) (Y : I → Ω → K) (a r : I → K → ℝ) (h : List Ω)
    (he : ∀ i x, tally Y i x h = h.length * a i x) :
    fitScore w Y r h = h.length * ∑ i, w i * ∑ x, a i x * log (r i x) := by
  rw [fit_grouped, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_sum (a := (h.length : ℝ))]
  simp only [he, mul_assoc]

end QuartetReplication
