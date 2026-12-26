import ConditionalMedians.Model

open scoped BigOperators

namespace ConditionalMediansDraft

theorem symmetric_component_identity {I C : Type*} [Fintype I] [DecidableEq C]
    (weights : I → ℚ) (profile : I → Finset C) (candidate : Finset C) :
    distanceLoss weights profile candidate =
      (∑ i, weights i * ((profile i).card : ℚ)) +
      (∑ i, weights i) * (candidate.card : ℚ) -
      2 * ∑ c ∈ candidate, support weights profile c := by
  classical
  have expand (i : I) :
      weights i * (symmCount candidate (profile i) : ℚ) =
        weights i * ((profile i).card : ℚ) + weights i * (candidate.card : ℚ) -
          2 * (weights i * ((candidate ∩ profile i).card : ℚ)) := by
    have hc := Finset.card_sdiff_add_card_inter candidate (profile i)
    have hp := Finset.card_sdiff_add_card_inter (profile i) candidate
    rw [Finset.inter_comm (profile i) candidate] at hp
    have hc' : (((candidate \ profile i).card : ℕ) : ℚ) +
        ((candidate ∩ profile i).card : ℚ) = (candidate.card : ℚ) := by exact_mod_cast hc
    have hp' : (((profile i \ candidate).card : ℕ) : ℚ) +
        ((candidate ∩ profile i).card : ℚ) = ((profile i).card : ℚ) := by exact_mod_cast hp
    simp only [symmCount, Nat.cast_add]
    rw [← hc', ← hp']
    ring
  have intersections :
      (∑ i, weights i * ((candidate ∩ profile i).card : ℚ)) =
        ∑ c ∈ candidate, support weights profile c := by
    calc
      _ = ∑ i : I, ∑ c ∈ candidate, if c ∈ profile i then weights i else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter]
        ring
      _ = _ := Finset.sum_comm
  simp_rw [distanceLoss, expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, intersections]

theorem fixed_scaffold_median {I O H : Type*} [Fintype I]
    [DecidableEq O] [DecidableEq H]
    (w : I → ℚ) (orders : I → Finset O) (hybrids : I → Finset H)
    (bestOrder otherOrder : Finset O) (bestHybrid otherHybrid : Finset H)
    (orderCount : bestOrder.card = otherOrder.card)
    (hybridCount : bestHybrid.card = otherHybrid.card)
    (orderMode : (∑ c ∈ otherOrder, support w orders c) ≤
      ∑ c ∈ bestOrder, support w orders c)
    (hybridMode : (∑ c ∈ otherHybrid, support w hybrids c) ≤
      ∑ c ∈ bestHybrid, support w hybrids c)
    (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    a * distanceLoss w orders bestOrder + b * distanceLoss w hybrids bestHybrid ≤
      a * distanceLoss w orders otherOrder + b * distanceLoss w hybrids otherHybrid := by
  have ho : distanceLoss w orders bestOrder ≤ distanceLoss w orders otherOrder := by
    rw [symmetric_component_identity, symmetric_component_identity, orderCount]
    linarith
  have hh : distanceLoss w hybrids bestHybrid ≤ distanceLoss w hybrids otherHybrid := by
    rw [symmetric_component_identity, symmetric_component_identity, hybridCount]
    linarith
  exact add_le_add (mul_le_mul_of_nonneg_left ho ha.le) (mul_le_mul_of_nonneg_left hh hb.le)

set_option linter.unusedVariables false in
theorem component_regret (weight support : ℚ) (selected : Bool)
    (he : 0 ≤ support ∧ support ≤ weight) :
    featureLoss weight support selected - min support (weight-support) =
      if (selected = true ∧ 2*support < weight) ∨
        (selected = false ∧ weight < 2*support) then
        |2*support-weight| else 0 := by
  rcases lt_trichotomy (2 * support) weight with h | h | h
  · have hm : min support (weight - support) = support := min_eq_left (by linarith)
    have habs : |2 * support - weight| = weight - 2 * support := by
      rw [abs_of_neg (by linarith)]
      ring
    cases selected <;> simp [featureLoss, hm, h, not_lt_of_ge h.le, habs] <;> linarith
  · have hm : min support (weight - support) = support := min_eq_left (by linarith)
    cases selected <;> simp [featureLoss, hm, h] <;> linarith
  · have hm : min support (weight - support) = weight - support := min_eq_right (by linarith)
    have habs : |2 * support - weight| = 2 * support - weight := abs_of_pos (by linarith)
    cases selected <;> simp [featureLoss, hm, h, not_lt_of_ge h.le, habs] <;> linarith

theorem weighted_global_counterexample_family (blob circle hybrid : ℚ)
    (hb : 0 < blob) (hc : 0 < circle) (hh : 0 < hybrid) :
    ∃ multiplicity : ℕ, 0 < multiplicity ∧
      0 < (11*(multiplicity : ℚ)-1)*circle +
        (9*(multiplicity : ℚ)-1)*hybrid - blob := by
  have denom : 0 < 11 * circle + 9 * hybrid := by positivity
  have numer : 0 < blob + circle + hybrid := by positivity
  obtain ⟨r, hr⟩ := exists_nat_gt ((blob + circle + hybrid) / (11 * circle + 9 * hybrid))
  have rpos : (0 : ℚ) < (r : ℚ) := lt_trans (div_pos numer denom) hr
  refine ⟨r, by exact_mod_cast rpos, ?_⟩
  have h := (div_lt_iff₀ denom).mp hr
  nlinarith

theorem fixed_scaffold_jaccard_witness :
    threeOrderLoss circle00 = 4 ∧ threeOrderLoss circle01 = 11/3 := by
  decide +kernel

theorem unique_minimum_reinforcement {C : Type*} (loss1 loss2 : C → ℚ)
    (candidate : C) (h1 : ∀ other, other ≠ candidate → loss1 candidate < loss1 other)
    (h2 : ∀ other, other ≠ candidate → loss2 candidate < loss2 other) :
    ∀ other, other ≠ candidate →
      loss1 candidate + loss2 candidate < loss1 other + loss2 other := by
  intro other hne
  exact add_lt_add (h1 other hne) (h2 other hne)

theorem root_score_edge_delta {B V : Type*} [Fintype B] [DecidableEq B]
    (base : ℚ) (gap : B → ℚ) (side : B → V → Bool) (beforeRoot afterRoot : V)
    (changed : Finset B) (hs : ∀ b, b ∉ changed → side b beforeRoot = side b afterRoot) :
    rootScore base gap side afterRoot - rootScore base gap side beforeRoot =
      ∑ b ∈ changed,
        ((if side b beforeRoot then gap b else 0) - (if side b afterRoot then gap b else 0)) := by
  unfold rootScore
  rw [show base - (∑ b, if side b afterRoot then gap b else 0) -
       (base - (∑ b, if side b beforeRoot then gap b else 0)) =
       (∑ b, if side b beforeRoot then gap b else 0) -
       (∑ b, if side b afterRoot then gap b else 0) by ring]
  rw [← Finset.sum_sub_distrib]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  rw [hs b hb]
  exact sub_self _

end ConditionalMediansDraft
