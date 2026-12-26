module

public import VoteWeights.Bernoulli
public import VoteWeights.CutsMask

public noncomputable section

namespace VoteWeights

open Finset Filter
open scoped Classical Topology

theorem success_eq_chance {m r : ℕ} (f : Fin m → Option (Fin r)) (a b : ℝ) (k : ℕ → ℝ) :
    successProbability f a b k =
      chance (pool f) (edgeProb m a b) (fun G => WCC G k univ (univ.image (block m))) := by
  rfl

private theorem low_degree_bound {m r : ℕ} (f : Fin m → Option (Fin r))
    (a b : ℝ) (k : ℕ → ℝ) (j : Fin r) (hm : 1 < m)
    (bounds : ∀ e ∈ pool f, edgeProb m a b e ∈ Set.Icc 0 1)
    (q : ℝ) (hq : q = a * Real.log m / m) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (mass : ℝ) (hmass : mass = (univ.filter (fun v => f v = some j)).card *
      binTail ((univ.filter fun v => f v = none).card +
        (univ.filter fun v => f v = some j).card - 1) q (k m))
    (hpos : 0 < mass) :
    successProbability f a b k ≤ 1 / mass + q / (1 - q) := by
  let I := univ.filter fun v => f v = some j
  let n := (univ.filter fun v => f v = none).card + I.card - 1
  let D := fun v : Fin m => cutPool f (block m 0) {(0, v)}
  have vertex (v : Fin m) : (0, v) ∈ block m 0 := mem_block.mpr rfl
  have sub (v : Fin m) (_ : v ∈ I) : D v ⊆ pool f := filter_subset ..
  have size (v : Fin m) (hv : v ∈ I) : (D v).card = n :=
    card_cutPool_singleton_some f (vertex v) (mem_filter.mp hv).2
  have prob (v : Fin m) (_ : v ∈ I) (e : Link m) (he : e ∈ D v) : edgeProb m a b e = q :=
    (edgeProb_internal a b (singleton_subset_iff.mpr (vertex v)) he).trans hq.symm
  have overlap (v : Fin m) (_ : v ∈ I) (w : Fin m) (_ : w ∈ I) (hne : v ≠ w) :
      (D v ∩ D w).card ≤ 1 :=
    card_cutPool_inter_le_one f (block m 0) (fun h => hne (congrArg Prod.snd h))
  rw [success_eq_chance, hmass]
  apply le_trans _ (chance_no_low_le (pool f) (edgeProb m a b) bounds I D n q (k m)
    hq₀ hq₁ sub size prob overlap (hpos.trans_eq hmass))
  apply chance_mono _ _ bounds
  intro G hG win
  rintro ⟨v, _, low⟩
  have side : eligibleSide (block m 0) {(0, v)} := by
    refine ⟨singleton_nonempty _, Finset.ssubset_iff_subset_ne.mpr
      ⟨singleton_subset_iff.mpr (vertex v), ?_⟩⟩
    intro eq
    have hc := congrArg Finset.card eq
    rw [card_singleton, card_block] at hc
    exact hm.ne hc
  have high := wcc_internal_gt win 0 {(0, v)} side
  rw [cutWeight_eq_card hG] at high
  exact high.not_ge low

theorem low_degree_failure {r : ℕ} (f : (m : ℕ) → Fin m → Option (Fin r))
    (a b : ℝ) (k : ℕ → ℝ) (j : Fin r)
    (hsize : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      δ * m ≤ ((univ.filter fun v => f m v = some j).card : ℝ))
    (hp : Tendsto (fun m : ℕ => a * Real.log m / (m : ℝ)) atTop (𝓝 0))
    (bounds : ∀ᶠ m in atTop, ∀ e ∈ pool (f m), edgeProb m a b e ∈ Set.Icc 0 1)
    (ha : 0 < a)
    (rare : Tendsto (fun m : ℕ => (m : ℝ) *
      binTail ((univ.filter fun v => f m v = none).card +
        (univ.filter fun v => f m v = some j).card - 1)
          (a * Real.log m / m) (k m)) atTop atTop) :
    Tendsto (fun m => successProbability (f m) a b k) atTop (𝓝 0) := by
  let q := fun m : ℕ => a * Real.log m / (m : ℝ)
  let size := fun m => (univ.filter fun v => f m v = some j).card
  let n := fun m => (univ.filter fun v => f m v = none).card + size m - 1
  let μ := fun m => (size m : ℝ) * binTail (n m) (q m) (k m)
  obtain ⟨δ, hδ, large⟩ := hsize
  have small : ∀ᶠ m in atTop, 0 ≤ q m ∧ q m < 1 := by
    filter_upwards [eventually_ge_atTop 1, hp.eventually_lt_const zero_lt_one] with m hm hq
    have lg := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm)
    exact ⟨div_nonneg (mul_nonneg ha.le lg) (Nat.cast_nonneg _), hq⟩
  have divergent : Tendsto μ atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (rare.const_mul_atTop hδ)
    filter_upwards [large, small] with m hs hq
    change δ * ((m : ℝ) * binTail (n m) (q m) (k m)) ≤ μ m
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (binTail_nonneg _ _ _ ⟨hq.1, hq.2.le⟩)
  have upper : Tendsto (fun m => 1 / μ m + q m / (1 - q m)) atTop (𝓝 0) := by
    have residual := hp.div (tendsto_const_nhds.sub hp) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa only [one_div, sub_zero, zero_div, add_zero, q, Pi.inv_apply, Pi.div_apply] using
      divergent.inv_tendsto_atTop.add residual
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [bounds] with m hm
    rw [success_eq_chance]
    exact chance_nonneg _ _ hm _
  · filter_upwards [bounds, small, eventually_gt_atTop 1,
      divergent.eventually (eventually_gt_atTop 0)] with m hbound hq hm hμ
    exact low_degree_bound (f m) a b k j hm hbound (q m) rfl hq.1 hq.2 (μ m) rfl hμ

end VoteWeights
