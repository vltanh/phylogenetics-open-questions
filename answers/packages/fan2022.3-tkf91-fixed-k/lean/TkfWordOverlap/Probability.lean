module

public import TkfWordOverlap.Core

public section

open Filter
open scoped BigOperators Topology

namespace TkfWordOverlap

/-- The equilibrium root-length probabilities sum to one. -/
theorem geometricWeight_normalized {A : Type} [Fintype A] (r : Rates A)
    (hsub : r.insertion < r.deletion) : HasSum (geometricWeight r) 1 := by
  let p := r.insertion / r.deletion
  have p_nonneg : 0 ≤ p := div_nonneg r.insertionPos.le r.deletionPos.le
  have p_lt : p < 1 := (div_lt_one r.deletionPos).2 hsub
  have hp : 1 - p ≠ 0 := by linarith
  convert (hasSum_geometric_of_lt_one p_nonneg p_lt).mul_left (1 - p) using 1
  · rfl
  · field_simp

/-- The equilibrium probability of a root length at least `b`. -/
theorem geometricWeight_tail {A : Type} [Fintype A] (r : Rates A)
    (hsub : r.insertion < r.deletion) (b : ℕ) :
    HasSum (fun m => geometricWeight r (b + m)) ((r.insertion / r.deletion)^b) := by
  convert (geometricWeight_normalized r hsub).mul_left ((r.insertion / r.deletion)^b) using 1
  · funext m
    simp [geometricWeight, pow_add]
    ring
  · simp

/-- The mean of the equilibrium root length is insertion rate divided by the rate gap. -/
theorem geometricWeight_mean {A : Type} [Fintype A] (r : Rates A)
    (hsub : r.insertion < r.deletion) :
    HasSum (fun m => geometricWeight r m * (m : ℝ))
      (r.insertion / (r.deletion - r.insertion)) := by
  let p := r.insertion / r.deletion
  have p_nonneg : 0 ≤ p := div_nonneg r.insertionPos.le r.deletionPos.le
  have p_lt : p < 1 := (div_lt_one r.deletionPos).2 hsub
  have hp : 1 - p ≠ 0 := by linarith
  have normp : ‖p‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg p_nonneg] using p_lt
  convert (hasSum_coe_mul_geometric_of_norm_lt_one normp).mul_left (1 - p) using 1
  · funext m
    change (1 - p) * p ^ m * (m : ℝ) = (1 - p) * ((m : ℝ) * p ^ m)
    ring
  · have hd := r.deletionPos.ne'
    have hg : r.deletion - r.insertion ≠ 0 := sub_ne_zero.mpr hsub.ne'
    dsimp [p]
    field_simp

/-- The near-critical scaling of the equilibrium root-length mean. -/
theorem geometricWeight_scaled_mean {A : Type} [Fintype A] (r : Rates A)
    (hsub : r.insertion < r.deletion) :
    (r.deletion - r.insertion)^2 * (∑' m, geometricWeight r m * (m : ℝ)) =
      r.insertion * (r.deletion - r.insertion) := by
  have hg : r.deletion - r.insertion ≠ 0 := sub_ne_zero.mpr hsub.ne'
  rw [(geometricWeight_mean r hsub).tsum_eq]
  field_simp

/-- An eventual one-sided rare-event comparison transfers convergence to zero. -/
theorem eventMass_tendsto_zero_of_comparison {p q err : ℕ → ℝ}
    (hq : ∀ n, 0 ≤ q n) (hp : Tendsto p atTop (𝓝 0))
    (he : Tendsto err atTop (𝓝 0))
    (bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in atTop, q n ≤ C * p n + err n + ε) :
    Tendsto q atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Filter.Eventually.of_forall (fun n => ha.trans_le (hq n)), ?_⟩
  intro a ha
  obtain ⟨C, hC⟩ := bound (a / 2) (by positivity)
  have hzero : Tendsto (fun n => C * p n + err n) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_const_nhds.mul hp).add he (f := fun n => C * p n)
  have hsmall := (tendsto_order.1 hzero).2 (a / 2) (by positivity)
  filter_upwards [hC, hsmall] with n hn ht
  linarith

end TkfWordOverlap
