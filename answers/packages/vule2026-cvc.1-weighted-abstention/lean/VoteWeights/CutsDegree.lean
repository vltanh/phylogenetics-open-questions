module

public import VoteWeights.Degree
public import VoteWeights.Failure
public import VoteWeights.Singleton
public import VoteWeights.SumCuts

public noncomputable section

namespace VoteWeights

open Finset Filter
open scoped Topology

/-- The available degree in a covered fragment counts the abstainers and
the fragment, excluding the vertex itself. -/
theorem fragment_degree_rounding {r : ℕ} (fragment : (m : ℕ) → Fin m → Option (Fin r))
    (ρ : ℝ) (share : Fin r → ℝ)
    (rounding : ∃ C, ∀ᶠ m in atTop, ∀ i : Option (Fin r),
      |((univ.filter fun v => fragment m v = i).card : ℝ) -
        (match i with | none => ρ | some j => share j) * (m : ℝ)| ≤ C) (j : Fin r) :
    ∃ C, ∀ᶠ m in atTop, |(((univ.filter fun v => fragment m v = none).card +
      (univ.filter fun v => fragment m v = some j).card - 1 : ℕ) : ℝ) -
      (ρ + share j) * m| ≤ C := by
  obtain ⟨C,hC⟩ := rounding
  refine ⟨2 * C + 1, ?_⟩
  filter_upwards [hC] with m h
  let H := (univ.filter fun v => fragment m v = none).card
  let B := (univ.filter fun v => fragment m v = some j).card
  have hH : |(H : ℝ) - ρ * m| ≤ C := h none
  have hB : |(B : ℝ) - share j * m| ≤ C := h (some j)
  have hu : ((H + B - 1 : ℕ) : ℝ) ≤ (H : ℝ) + B := by
    exact_mod_cast (show H + B - 1 ≤ H + B by omega)
  have hl : (H : ℝ) + B ≤ ((H + B - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show H + B ≤ H + B - 1 + 1 by omega)
  change |((H + B - 1 : ℕ) : ℝ) - (ρ + share j) * m| ≤ 2 * C + 1
  rw [abs_le] at hH hB ⊢
  constructor <;> linarith

theorem vote_singletons_limit {r : ℕ} (several : 2 ≤ r)
    (fragment : (m : ℕ) → Fin m → Option (Fin r))
    (a b c ρ critical : ℝ) (share : Fin r → ℝ) (threshold : ℕ → ℝ)
    (a_pos : 0 < a) (_b_nonneg : 0 ≤ b) (c_pos : 0 < c) (abstain : ρ ∈ Set.Ioo 0 1)
    (each : ∀ i, 0 < share i) (total : (∑ i, share i) = 1 - ρ)
    (critical_gt : c < critical) (critical_eq : degreeRate c critical = 1)
    (rounding : ∃ C, ∀ᶠ m in atTop, ∀ i : Option (Fin r),
      |((univ.filter fun v => fragment m v = i).card : ℝ) -
        (match i with | none => ρ | some j => share j) * (m : ℝ)| ≤ C)
    (log_threshold : ∃ C, ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (good : ∀ i, critical ≤ a * (ρ + share i))
    (hp : ∀ᶠ m in atTop, ∀ e ∈ pool (fragment m), edgeProb m a b e ∈ Set.Icc 0 1)
    (i : Fin 2) :
    Tendsto (fun m => chance (pool (fragment m)) (edgeProb m a b)
      (fun G => ∃ x ∈ block m i, (cutWeight G (block m i) {x} : ℝ) ≤ threshold m))
      atTop (𝓝 0) := by
  apply singleton_failure_limit fragment a b threshold hp a_pos _ i
  intro j
  cases j with
  | none =>
    have size : ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, |((m - 1 : ℕ) : ℝ) - 1 * m| ≤ C := by
      refine ⟨1, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with m hm
      rw [Nat.cast_pred hm, one_mul, sub_right_comm, sub_self]
      norm_num
    have hac : critical ≤ a * 1 := by
      let j : Fin r := ⟨0, by omega⟩
      have hj : share j ≤ 1 - ρ := by
        rw [← total]
        exact single_le_sum (f := share) (fun v _ => (each v).le) (mem_univ j)
      exact (good j).trans (mul_le_mul_of_nonneg_left (by linarith) a_pos.le)
    exact degree_upper (fun m => m - 1) threshold a 1 c critical a_pos one_pos c_pos
      critical_gt critical_eq size log_threshold hac
  | some j =>
    exact degree_upper (fun m => (univ.filter fun v => fragment m v = none).card +
      (univ.filter fun v => fragment m v = some j).card - 1)
      threshold a (ρ + share j) c critical a_pos (add_pos abstain.1 (each j)) c_pos
      critical_gt critical_eq (fragment_degree_rounding fragment ρ share rounding j)
      log_threshold (good j)

theorem vote_degree_failure {r : ℕ} (several : 2 ≤ r)
    (fragment : (m : ℕ) → Fin m → Option (Fin r))
    (a b c ρ critical : ℝ) (share : Fin r → ℝ) (threshold : ℕ → ℝ)
    (a_pos : 0 < a) (_b_nonneg : 0 ≤ b) (c_pos : 0 < c) (abstain : ρ ∈ Set.Ioo 0 1)
    (each : ∀ i, 0 < share i) (_total : (∑ i, share i) = 1 - ρ)
    (critical_gt : c < critical) (critical_eq : degreeRate c critical = 1)
    (rounding : ∃ C, ∀ᶠ m in atTop, ∀ i : Option (Fin r),
      |((univ.filter fun v => fragment m v = i).card : ℝ) -
        (match i with | none => ρ | some j => share j) * (m : ℝ)| ≤ C)
    (log_threshold : ∃ C, ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (bad : ¬ ∀ i, critical ≤ a * (ρ + share i))
    (hp : ∀ᶠ m in atTop, ∀ e ∈ pool (fragment m), edgeProb m a b e ∈ Set.Icc 0 1) :
    Tendsto (fun m => successProbability (fragment m) a b threshold) atTop (𝓝 0) := by
  have hne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨j, _, hmin⟩ := exists_min_image univ share hne
  have regime : a * (ρ + share j) < critical := by
    by_contra! h
    apply bad
    intro i
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hmin i (mem_univ i)) ρ) a_pos.le)
  refine low_degree_failure fragment a b threshold j ?_ (small_probability a) hp a_pos ?_
  · obtain ⟨C, hC⟩ := rounding
    have hδ := half_pos (each j)
    refine ⟨share j / 2, hδ, ?_⟩
    have hlim : Tendsto (fun m : ℕ => (share j / 2) * m) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hδ
    filter_upwards [hC, hlim.eventually (eventually_ge_atTop C)] with m h hm
    have h' : |((univ.filter fun v => fragment m v = some j).card : ℝ) -
        share j * m| ≤ C := h (some j)
    linarith [(abs_le.mp h').1]
  · exact degree_lower (fun m => (univ.filter fun v => fragment m v = none).card +
      (univ.filter fun v => fragment m v = some j).card - 1)
      threshold a (ρ + share j) c critical a_pos (add_pos abstain.1 (each j)) c_pos
      critical_gt critical_eq (fragment_degree_rounding fragment ρ share rounding j)
      log_threshold regime

end VoteWeights
