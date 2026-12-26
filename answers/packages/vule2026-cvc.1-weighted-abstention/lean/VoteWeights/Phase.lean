module

public import VoteWeights.Limits
public import VoteWeights.CutsDegree
public import VoteWeights.CutsTie

@[expose] public noncomputable section

namespace VoteWeights

open Filter Finset
open scoped BigOperators Classical Topology

private lemma phase_of_bounds {r : ℕ} (several : 2 ≤ r)
    (fragment : (m : ℕ) → Fin m → Option (Fin r))
    (a b c ρ critical : ℝ) (share : Fin r → ℝ) (threshold : ℕ → ℝ)
    (a_pos : 0 < a) (b_nonneg : 0 ≤ b) (c_pos : 0 < c) (abstain : ρ ∈ Set.Ioo 0 1)
    (each : ∀ i, 0 < share i) (total : (∑ i, share i) = 1 - ρ)
    (critical_gt : c < critical) (critical_eq : degreeRate c critical = 1)
    (rounding : ∃ C, ∀ᶠ m in atTop, ∀ i : Option (Fin r),
      |(((Finset.univ.filter fun v => fragment m v = i).card : ℕ) : ℝ) -
        (match i with | none => ρ | some j => share j) * (m : ℝ)| ≤ C)
    (log_threshold : ∃ C, ∀ᶠ m in atTop,
      |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (result : ℕ → ℝ)
    (feasible : ∀ m, 0 < m → (∀ e ∈ pool (fragment m), edgeProb m a b e ∈ Set.Icc 0 1) →
      0 ≤ result m ∧ result m ≤ successProbability (fragment m) a b threshold)
    (sandwich : ∀ m, 0 < m → (∀ e ∈ pool (fragment m), edgeProb m a b e ∈ Set.Icc 0 1) →
      let reach := chance (pool (fragment m)) (edgeProb m a b)
        (fun G => (cutWeight G univ (block m 0) : ℝ) ≤ threshold (2*m))
      let err := ∑ i : Fin 2, chance (pool (fragment m)) (edgeProb m a b)
        (badBlock i (max (threshold (2*m)) (threshold m)))
      reach - err ≤ result m ∧ result m ≤ reach) :
    Tendsto result atTop
      (nhds (if ∀ i, critical ≤ a * (ρ + share i) then
         if b * (2 * ρ - ρ ^ 2) < c then 1
         else if b * (2 * ρ - ρ ^ 2) = c then 1 / 2 else 0
       else 0)) := by
  have hp := pool_bounds fragment a b a_pos b_nonneg
  split
  next good =>
    have cross := cross_limit fragment a b c ρ threshold b_nonneg c_pos abstain
      (by
        obtain ⟨C, h⟩ := rounding
        refine ⟨C, ?_⟩
        filter_upwards [h] with m hm using hm none) log_threshold
    let t := fun m => max (threshold (2*m)) (threshold m)
    have ht := max_threshold threshold c log_threshold
    have err (i : Fin 2) : Tendsto (fun m => chance (pool (fragment m))
        (edgeProb m a b) (badBlock i (t m))) atTop (𝓝 0) := by
      have single := vote_singletons_limit several fragment a b c ρ critical share t
        a_pos b_nonneg c_pos abstain each total critical_gt critical_eq rounding ht good hp i
      have multiple := vote_multiple_limit several fragment a b c ρ critical share t
        a_pos c_pos abstain.1 critical_gt critical_eq rounding ht good hp i
      have lim := single.add multiple
      rw [zero_add] at lim
      apply squeeze_zero' _ _ lim
      · filter_upwards [hp] with m hm using chance_nonneg _ _ hm _
      · filter_upwards [hp] with m hm using chance_or_le _ _ hm _ _
    have e := tendsto_finsetSum univ (fun i _ => err i)
    rw [sum_const_zero] at e
    have l := cross.sub e
    rw [sub_zero] at l
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l cross
    · filter_upwards [hp,eventually_gt_atTop 0] with m hm pos using
        (sandwich m pos hm).1
    · filter_upwards [hp,eventually_gt_atTop 0] with m hm pos using
        (sandwich m pos hm).2
  next bad =>
    have fail := vote_degree_failure several fragment a b c ρ critical share threshold
      a_pos b_nonneg c_pos abstain each total critical_gt critical_eq rounding log_threshold bad hp

    apply squeeze_zero' _ _ fail
    · filter_upwards [hp,eventually_gt_atTop 0] with m h pos using (feasible m pos h).1
    · filter_upwards [hp,eventually_gt_atTop 0] with m h pos using (feasible m pos h).2

theorem cvc_wcc_phase {r : ℕ} (several : 2 ≤ r)
    (fragment : (m : ℕ) → Fin m → Option (Fin r))
    (a b c ρ critical : ℝ) (share : Fin r → ℝ) (threshold : ℕ → ℝ)
    (a_pos : 0 < a) (b_nonneg : 0 ≤ b) (c_pos : 0 < c) (abstain : ρ ∈ Set.Ioo 0 1)
    (each : ∀ i, 0 < share i) (total : (∑ i, share i) = 1 - ρ)
    (critical_gt : c < critical) (critical_eq : degreeRate c critical = 1)
    (rounding : ∃ C, ∀ᶠ m in atTop, ∀ i : Option (Fin r),
      |(((Finset.univ.filter fun v => fragment m v = i).card : ℕ) : ℝ) -
        (match i with | none => ρ | some j => share j) * (m : ℝ)| ≤ C)
    (log_threshold : ∃ C, ∀ᶠ m in atTop,
      |threshold m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => successProbability (fragment m) a b threshold) atTop
      (nhds (if ∀ i, critical ≤ a * (ρ + share i) then
         if b * (2 * ρ - ρ ^ 2) < c then 1
         else if b * (2 * ρ - ρ ^ 2) = c then 1 / 2 else 0
       else 0)) := by
  apply phase_of_bounds several fragment a b c ρ critical share threshold a_pos
    b_nonneg c_pos abstain each total critical_gt critical_eq rounding log_threshold
  · intro m _ hp
    rw [success_eq_chance]
    exact ⟨chance_nonneg _ _ hp _, le_rfl⟩
  · exact fun m pos hm => success_bound (fragment m) a b threshold pos hm

theorem selected_wcc_phase {r : ℕ} (several : 2 ≤ r)
    (fragment : (m : ℕ) → Fin m → Option (Fin r))
    (a b c ρ critical : ℝ) (share : Fin r → ℝ) (threshold : ℕ → ℝ)
    (a_pos : 0 < a) (b_nonneg : 0 ≤ b) (c_pos : 0 < c) (abstain : ρ ∈ Set.Ioo 0 1)
    (each : ∀ i, 0 < share i) (total : (∑ i, share i) = 1 - ρ)
    (critical_gt : c < critical) (critical_eq : degreeRate c critical = 1)
    (rounding : ∃ C, ∀ᶠ m in atTop, ∀ i : Option (Fin r),
      |(((Finset.univ.filter fun v => fragment m v = i).card : ℕ) : ℝ) -
        (match i with | none => ρ | some j => share j) * (m : ℝ)| ≤ C)
    (log_threshold : ∃ C, ∀ᶠ m in atTop,
      |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (out : (m : ℕ) → Finset (Link m) → Finset (Finset (Vert m)))
    (valid : ∀ m G, WCC G threshold univ (out m G)) :
    Tendsto (fun m => chance (pool (fragment m)) (edgeProb m a b)
      (fun G => out m G = univ.image (block m))) atTop
      (nhds (if ∀ i, critical ≤ a * (ρ + share i) then
         if b * (2 * ρ - ρ ^ 2) < c then 1
         else if b * (2 * ρ - ρ ^ 2) = c then 1 / 2 else 0
       else 0)) := by
  apply phase_of_bounds several fragment a b c ρ critical share threshold a_pos
    b_nonneg c_pos abstain each total critical_gt critical_eq rounding log_threshold
  · intro m _ hp
    rw [success_eq_chance]
    exact ⟨chance_nonneg _ _ hp _, chance_mono _ _ hp _ _ (fun G _ h => h ▸ valid m G)⟩
  · exact fun m pos hm => rule_bound (fragment m) a b threshold pos (out m) (valid m) hm

end VoteWeights
