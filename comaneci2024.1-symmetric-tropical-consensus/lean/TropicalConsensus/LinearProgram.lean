import TropicalConsensus.Regularity

namespace TropicalConsensus

open Finset

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {σ : Type*} [Fintype σ] [Nonempty σ]

lemma loss_le_LPCost {v : σ → ι → ℝ} {x : ι → ℝ} {hi lo : σ → ℝ}
    (h : LPBounds v x hi lo) : loss v x ≤ LPCost hi lo := by
  apply Finset.sum_le_sum
  intro s _
  have ha : peak (fun i => x i - v s i) ≤ hi s := peak_le (fun i => (h s i).2)
  have hb : peak (fun i => v s i - x i) ≤ -lo s := by
    apply peak_le
    intro i
    have hc := (h s i).1
    linarith
  unfold tropicalDist
  linarith

lemma LPBounds_exact (v : σ → ι → ℝ) (x : ι → ℝ) :
    LPBounds v x (fun s => peak (fun i => x i - v s i))
      (fun s => -peak (fun i => v s i - x i)) := by
  intro s i
  constructor
  · have h := le_peak (fun i => v s i - x i) i
    linarith
  · exact le_peak (fun i => x i - v s i) i

lemma LPCost_exact (v : σ → ι → ℝ) (x : ι → ℝ) :
    LPCost (fun s => peak (fun i => x i - v s i))
      (fun s => -peak (fun i => v s i - x i)) = loss v x := by
  simp [LPCost, loss, tropicalDist, sub_neg_eq_add]

/-- Exact LP formulation: a residual-bound objective realizes precisely the loss sublevel set. -/
theorem lp_sublevel_exact (v : σ → ι → ℝ) (x : ι → ℝ) (r : ℝ) :
    (∃ hi lo, LPBounds v x hi lo ∧ LPCost hi lo ≤ r) ↔ loss v x ≤ r := by
  constructor
  · rintro ⟨hi, lo, h, hr⟩
    exact (loss_le_LPCost h).trans hr
  · intro h
    refine ⟨_, _, LPBounds_exact v x, ?_⟩
    simpa [LPCost_exact] using h

/-- Correctness of the second LP, including its unique selected coordinate vector. -/
theorem two_lp_selector (v : σ → ι → ℝ) {z x : ι → ℝ} (hz : IsFW v z)
    {hi lo : σ → ℝ} (hbound : LPBounds v x hi lo)
    (hcost : LPCost hi lo ≤ loss v z) (hx0 : x ≤ 0)
    (hmax : ∀ (y : ι → ℝ) (hi' lo' : σ → ℝ), LPBounds v y hi' lo' →
      LPCost hi' lo' ≤ loss v z → y ≤ 0 → (∑ i, y i) ≤ ∑ i, x i) :
    x = greatestFW v := by
  have hx : IsFW v x := fun y => (loss_le_LPCost hbound).trans (hcost.trans (hz y))
  apply greatestFW_unique_sum_maximizer v hx hx0
  intro y hy hy0
  apply hmax y _ _ (LPBounds_exact v y)
  · simpa [LPCost_exact] using hy z
  · exact hy0

end TropicalConsensus
