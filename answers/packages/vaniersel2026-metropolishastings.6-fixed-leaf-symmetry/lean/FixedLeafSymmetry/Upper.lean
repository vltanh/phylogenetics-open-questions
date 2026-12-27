module

public import FixedLeafSymmetry.Uniform

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation FixedLeafSymmetry.Proof

noncomputable section

open scoped Classical

variable {n : ℕ}

variable {r : ℕ}

open Filter Topology

/-- `lem:positive` -/
theorem Proof.denominator_pos (hn : 0 < n) (hr : 2 ≤ r) : 0 < simple n r := by
  exact_mod_cast (weight_pos hn hr).trans_le (weight_le n r)

theorem low_rank (h : r ≤ 1) : moved n r = 0 := by
  have e := fold_bound n r
  simpa [Nat.sub_eq_zero_of_le h] using e

/-- `thm:upper` -/
theorem Proof.uniform_moved :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      ((n : ℝ)+r)^3 * moved n r ≤ B * r * (r-1 : ℝ) * weight n r := by
  let K := 32 + 64 * growthBase ^ 2
  obtain ⟨L, hl, hc⟩ := Estimate.uniform (K := K) (by unfold K; omega) (by unfold K; omega)
  have hbase : 0 < (growthBase : ℝ) := by exact_mod_cast growthBase_pos
  have hL : 0 < L := by linarith
  refine ⟨64 * (growthBase : ℝ)^2 * L, by positivity, 2*K+2, ?_⟩
  intro n r hn h
  match r with
  | 0 => simp [low_rank (r := 0) (by omega)]
  | 1 => simp [low_rank (r := 1) (by omega)]
  | r+2 =>
    have hk : 32 ≤ K := Nat.le_add_right _ _
    have he := Estimate.estimate (n := n) (r := r) (by omega) hl (hc n r hn (by omega))
    push_cast
    convert he using 1 <;> ring

/-- The same constant works for all leaf counts and all sufficiently large total sizes. `thm:upper` -/
theorem Proof.uniform_upper :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      ((n : ℝ)+r)^3 * probability n r ≤ B * r * (r-1 : ℝ) := by
  obtain ⟨B, hb, k, hk⟩ := uniform_moved
  refine ⟨B, hb, k, ?_⟩
  intro n r hn h
  by_cases hr : 2 ≤ r
  · have hpos : 0 < (simple n r : ℝ) := by exact_mod_cast denominator_pos hn hr
    have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
    rw [probability, ← mul_div_assoc, div_le_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (symmetric_le n r)) (by positivity)).trans
      ((hk n r hn h).trans (mul_le_mul_of_nonneg_left (weight_le n r)
        (by have ht : 0 ≤ (r : ℝ)-1 := by linarith
            positivity)))
  have hs := Nat.eq_zero_of_le_zero ((symmetric_le n r).trans (low_rank (by omega)).le)
  interval_cases r <;> simp [probability, hs]

theorem inverse_upper :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      probability n r ≤ B / ((n : ℝ)+r) := by
  obtain ⟨B, hb, k, hk⟩ := uniform_upper
  refine ⟨B, hb, k, ?_⟩
  intro n r hn h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu : (r : ℝ) * (r-1 : ℝ) ≤ ((n : ℝ)+r)^2 := by
    nlinarith [show 0 ≤ (n : ℝ)*r by positivity, show 0 ≤ (r : ℝ) by positivity]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < ((n : ℝ)+r)^2 by positivity)
  linarith only [hk n r hn h, mul_le_mul_of_nonneg_left hu hb.le]

theorem along_sizes {ι : Type*} {l : Filter ι} (n r : ι → ℕ)
    (hn : ∀ᶠ i in l, 0 < n i) (h : Tendsto (fun i => n i + r i) l atTop) :
    Tendsto (fun i => probability (n i) (r i)) l (𝓝 0) := by
  obtain ⟨B, _, k, hk⟩ := inverse_upper
  have ht : Tendsto (fun i => (n i : ℝ) + r i) l atTop := by
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a := B) ht)
    (Eventually.of_forall fun i => by unfold probability; positivity) ?_
  filter_upwards [hn, h.eventually (eventually_ge_atTop k)] with i hi hi'
  exact hk _ _ hi hi'

/-- The limit in the fixed-leaf conjecture is zero. `cor:limits` -/
theorem Proof.fixed_leaf_limit (n : ℕ) (hn : 0 < n) :
    Tendsto (fun r => probability n r) atTop (𝓝 0) :=
  along_sizes (fun _ => n) id (Eventually.of_forall fun _ => hn)
    (tendsto_atTop_mono (f := id) (fun i => Nat.le_add_left i n) tendsto_id)

/-- The same limit holds when the reticulation count varies with the number of leaves. `cor:limits` -/
theorem Proof.growing_leaves_limit (r : ℕ → ℕ) :
    Tendsto (fun n => probability n (r n)) atTop (𝓝 0) :=
  along_sizes id r (eventually_gt_atTop 0)
    (tendsto_atTop_mono (f := id) (fun i => Nat.le_add_right i (r i)) tendsto_id)

/-- `cor:limits` -/
theorem Proof.fixed_leaf_conjecture_false (n : ℕ) (hn : 0 < n) :
    ¬ Tendsto (fun r => probability n r) atTop (𝓝 1) :=
  fun h => zero_ne_one (tendsto_nhds_unique (fixed_leaf_limit n hn) h)

end
end FixedLeafSymmetry
