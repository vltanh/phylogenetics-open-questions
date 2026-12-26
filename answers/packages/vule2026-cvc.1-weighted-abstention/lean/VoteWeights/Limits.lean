module

public import VoteWeights.Multiple
public import VoteWeights.Failure
public import VoteWeights.CutsTie

@[expose] public noncomputable section

namespace VoteWeights

open Finset Filter
open scoped Classical Topology

lemma small_cross_probability (b : ℝ) :
    Tendsto (fun m : ℕ => b * Real.log m / (m : ℝ)^2) atTop (𝓝 0) := by
  simpa only [sq, div_div] using (small_probability b).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))

lemma pool_bounds {r : ℕ} (f : (m : ℕ) → Fin m → Option (Fin r))
    (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    ∀ᶠ m in atTop, ∀ e ∈ pool (f m), edgeProb m a b e ∈ Set.Icc 0 1 := by
  filter_upwards [(small_probability a).eventually_le_const zero_lt_one,
    (small_cross_probability b).eventually_le_const zero_lt_one] with m pa pb
  intro e _
  unfold edgeProb
  have l := Real.log_natCast_nonneg m
  split
  · exact ⟨by positivity, pa⟩
  · exact ⟨by positivity, pb⟩

lemma double_threshold (k : ℕ → ℝ) (c : ℝ)
    (ht : ∃ C, ∀ᶠ m in atTop, |k m - c * Real.log m| ≤ C) :
    ∃ C, ∀ᶠ m in atTop, |k (2*m) - c * Real.log m| ≤ C := by
  obtain ⟨C,h⟩ := ht
  have h2 : Tendsto (fun m : ℕ => 2*m) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro m
    change m ≤ 2*m
    omega
  refine ⟨C + |c * Real.log 2|, ?_⟩
  filter_upwards [h2.eventually h, eventually_gt_atTop 0] with m hm hpos
  push_cast at hm
  rw [Real.log_mul (by norm_num) (by positivity)] at hm
  rw [abs_le] at hm ⊢
  constructor <;> linarith [le_abs_self (c*Real.log 2), neg_le_abs (c*Real.log 2)]

lemma max_threshold (k : ℕ → ℝ) (c : ℝ)
    (ht : ∃ C, ∀ᶠ m in atTop, |k m - c * Real.log m| ≤ C) :
    ∃ C, ∀ᶠ m in atTop, |max (k (2*m)) (k m) - c * Real.log m| ≤ C := by
  obtain ⟨D, d⟩ := double_threshold k c ht
  obtain ⟨C, h⟩ := ht
  refine ⟨max D C, ?_⟩
  filter_upwards [h,d] with m hm dm
  rcases le_total (k m) (k (2*m)) with h | h
  · rw [max_eq_left h]
    exact dm.trans (le_max_left _ _)
  rw [max_eq_right h]
  exact hm.trans (le_max_right _ _)

lemma cross_limit {r : ℕ} (f : (m : ℕ) → Fin m → Option (Fin r))
    (a b c ρ : ℝ) (k : ℕ → ℝ) (hb : 0 ≤ b) (hc : 0 < c) (hr : ρ ∈ Set.Ioo 0 1)
    (rounding : ∃ C : ℝ, ∀ᶠ m in atTop,
      |((univ.filter fun v => f m v = none).card : ℝ) - ρ * m| ≤ C)
    (ht : ∃ C, ∀ᶠ m in atTop, |k m - c * Real.log m| ≤ C) :
    Tendsto (fun m => chance (pool (f m)) (edgeProb m a b)
      (fun G => (cutWeight G univ (block m 0) : ℝ) ≤ k (2*m))) atTop
      (𝓝 (if b * (2*ρ-ρ^2) < c then 1 else if b * (2*ρ-ρ^2) = c then 1/2 else 0)) := by
  simp_rw [chance_cut_cross]
  exact bin_log_limit _ _ (fun m => k (2*m)) _ c hc (by
    filter_upwards [(small_cross_probability b).eventually_le_const zero_lt_one] with m bound
    have := Real.log_natCast_nonneg m
    exact ⟨by positivity, bound⟩) (small_cross_probability b) (cross_mean f ρ b hr rounding)
      (double_threshold k c ht)

def badBlock {m : ℕ} (i : Fin 2) (t : ℝ) (G : Finset (Link m)) : Prop :=
  (∃ x ∈ block m i, (cutWeight G (block m i) {x} : ℝ) ≤ t) ∨ badMultiple i t G

lemma goodBlock {m : ℕ} (i : Fin 2) (t : ℝ) (G : Finset (Link m))
    (ok : ¬badBlock i t G) (A : Finset (Vert m)) (hne : A.Nonempty)
    (hA : A ⊆ block m i) (hs : A.card ≤ m/2) : t < (cutWeight G (block m i) A : ℝ) := by
  by_contra! cheap
  apply ok
  by_cases one : A.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp one
    exact Or.inl ⟨x, singleton_subset_iff.mp hA, cheap⟩
  have := card_pos.mpr hne
  exact Or.inr ⟨A, mem_filter.mpr ⟨mem_powerset.mpr hA, by omega, hs⟩, cheap⟩

lemma success_bound {m r : ℕ} (f : Fin m → Option (Fin r))
    (a b : ℝ) (k : ℕ → ℝ) (hm : 0 < m)
    (hp : ∀ e ∈ pool f, edgeProb m a b e ∈ Set.Icc 0 1) :
    let reach := chance (pool f) (edgeProb m a b)
      (fun G => (cutWeight G univ (block m 0) : ℝ) ≤ k (2*m))
    let err := ∑ i : Fin 2, chance (pool f) (edgeProb m a b)
      (badBlock i (max (k (2*m)) (k m)))
    reach - err ≤ successProbability f a b k ∧ successProbability f a b k ≤ reach := by
  intro reach err
  rw [success_eq_chance]
  constructor
  · apply sub_le_iff_le_add.mpr
    let W := fun G => WCC G k univ (univ.image (block m))
    let fail := fun (G : Finset (Link m)) => ∃ i ∈ (univ : Finset (Fin 2)), badBlock i (max (k (2*m)) (k m)) G
    refine le_trans ?_ ((chance_or_le _ _ hp W fail).trans
      (add_le_add le_rfl (chance_union_le _ _ hp univ (fun i => badBlock i (max (k (2*m)) (k m))))))
    apply chance_mono _ _ hp
    intro G _ h
    by_cases ok : fail G
    · exact .inr ok
    exact .inl (wcc_of_cuts hm h (fun i => goodBlock i _ G
      (fun bad => ok ⟨i,mem_univ _,bad⟩)))
  · exact chance_mono _ _ hp _ _ (fun _ _ hw => wcc_cross_le hm hw)

lemma rule_bound {m r : ℕ} (f : Fin m → Option (Fin r))
    (a b : ℝ) (k : ℕ → ℝ) (hm : 0 < m)
    (out : Finset (Link m) → Finset (Finset (Vert m))) (valid : ∀ G, WCC G k univ (out G))
    (hp : ∀ e ∈ pool f, edgeProb m a b e ∈ Set.Icc 0 1) :
    let reach := chance (pool f) (edgeProb m a b)
      (fun G => (cutWeight G univ (block m 0) : ℝ) ≤ k (2*m))
    let err := ∑ i : Fin 2, chance (pool f) (edgeProb m a b)
      (badBlock i (max (k (2*m)) (k m)))
    let hit := chance (pool f) (edgeProb m a b) (fun G => out G = univ.image (block m))
    reach - err ≤ hit ∧ hit ≤ reach := by
  intro reach err hit
  constructor
  · apply sub_le_iff_le_add.mpr
    let W := fun G => out G = univ.image (block m)
    let fail := fun (G : Finset (Link m)) => ∃ i ∈ (univ : Finset (Fin 2)), badBlock i (max (k (2*m)) (k m)) G
    refine le_trans ?_ ((chance_or_le _ _ hp W fail).trans
      (add_le_add le_rfl (chance_union_le _ _ hp univ (fun i => badBlock i (max (k (2*m)) (k m))))))
    apply chance_mono _ _ hp
    intro G _ h
    by_cases ok : fail G
    · exact .inr ok
    exact .inl (wcc_unique_of_cuts hm h (fun i => goodBlock i _ G
      (fun bad => ok ⟨i,mem_univ _,bad⟩)) (valid G))
  · exact chance_mono _ _ hp _ _ (fun G _ hw => wcc_cross_le hm (hw ▸ valid G))

end VoteWeights
