module

public import YangExactTriples.Defs

@[expose] public section

open scoped BigOperators

namespace YangExactTriplesChallenge

theorem chart_exact (p : SitePoint) :
    inTriangle p ↔ ∃ x y : ℝ, 0 ≤ y ∧ y ≤ x ∧ x ≤ 1 ∧ p = chart x y := by
  constructor
  · intro ⟨ho, hof, hfc, hsum⟩
    refine ⟨1 - 4 * p.other, p.const - p.favored, by linarith, by linarith, by linarith, ?_⟩
    cases p
    congr 1 <;> simp_all <;> linarith
  · rintro ⟨x, y, hy, hyx, hx, rfl⟩
    unfold inTriangle chart
    exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; ring⟩

theorem chart_likelihood_order (n₀ m h k : ℕ) (p : SitePoint) (hp : inTriangle p)
    (hh : h ≤ k) (hk : k ≤ m) : score n₀ m h p ≤ score n₀ m k p := by
  have ho := hp.1
  have hf := ho.trans hp.2.1
  have hc := hf.trans hp.2.2.1
  let factor := p.const ^ n₀ * p.favored ^ h * p.other ^ (m - k)
  have hleft : score n₀ m h p = factor * p.other ^ (k - h) := by
    have hz : m - h = m - k + (k - h) := by omega
    unfold score
    nth_rw 1 [hz]
    rw [pow_add]
    dsimp [factor]
    ring
  have hright : score n₀ m k p = factor * p.favored ^ (k - h) := by
    have hz : k = h + (k - h) := (Nat.add_sub_of_le hh).symm
    unfold score
    rw [show p.favored ^ k = p.favored ^ h * p.favored ^ (k - h) by
      nth_rw 1 [hz]
      rw [pow_add]]
    dsimp [factor]
    ring
  rw [hleft, hright]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ho hp.2.1 _) ?_
  exact mul_nonneg (mul_nonneg (pow_nonneg hc _) (pow_nonneg hf _)) (pow_nonneg ho _)

theorem conditioning_identity (n₀ : ℕ) (n : Counts) (i : Cherry)
    (p : SitePoint) (hp : inTriangle p) (hpos : p.const < 1) :
    groupedCountsMass n₀ n p i =
      (Nat.choose (n₀ + total n) (total n) : ℝ) *
        p.const ^ n₀ * (1 - p.const) ^ total n *
        conditionalCountsMass n (p.favored / (1 - p.const)) i := by
  have hm : 1 - p.const ≠ 0 := (sub_pos.mpr hpos).ne'
  have hs : p.const + p.favored + 2 * p.other = 1 := hp.2.2.2
  have hscaled (j : Cherry) : siteProb p i j =
      (1 - p.const) * cherryProb (p.favored / (1 - p.const)) i j := by
    by_cases h : i = j
    · simp [siteProb, cherryProb, h]
      field_simp [hm]
    · simp [siteProb, cherryProb, h]
      field_simp
      linarith
  have hprod : (∏ j : Cherry, (siteProb p i j) ^ n j) = (1 - p.const) ^ total n *
      ∏ j : Cherry, (cherryProb (p.favored / (1 - p.const)) i j) ^ n j := by
    simp only [hscaled, mul_pow, Finset.prod_mul_distrib, total]
    rw [Finset.prod_pow_eq_pow_sum]
  unfold groupedCountsMass conditionalCountsMass
  rw [hprod]
  ring

theorem total_countOn {m : ℕ} (w : Labels m) : total (countOn w) = m := by
  unfold total countOn
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private theorem uniform_word_weight {m : ℕ} (i : Cherry) (w : Labels m) :
    wordWeight (1 / 3) i w = (1 / 3 : ℝ) ^ m := by
  have hconst (j : Cherry) : cherryProb (1 / 3) i j = (1 / 3 : ℝ) := by
    by_cases h : i = j <;> norm_num [cherryProb, h]
  simp_rw [wordWeight, hconst]
  simp

theorem uniform_tail_count (n₀ m : ℕ) (i : Cherry) (h : Option Cherry) (t : ℝ) :
    conditionalTail n₀ m i (1 / 3) h t =
      ((Finset.univ.filter fun w : Labels m => t ≤ ratio n₀ h (countOn w)).card : ℝ) /
        (3 : ℝ) ^ m := by
  classical
  unfold conditionalTail
  simp only [← Finset.sum_filter, uniform_word_weight, Finset.sum_const, nsmul_eq_mul]
  rw [one_div, inv_pow, div_eq_mul_inv]

theorem exact_star_size (n₀ m : ℕ) (α : ℝ) (ha : 0 ≤ α) (_hb : α ≤ 1) :
    rejectMass n₀ m 0 (1 / 3) none α ≤ α := by
  classical
  rw [rejectMass, ← Finset.sum_filter]
  let rejected := Finset.univ.filter (fun w : Labels m => pValue n₀ none (countOn w) ≤ α)
  change (∑ w ∈ rejected, wordWeight (1 / 3) 0 w) ≤ α
  by_cases h : rejected.Nonempty
  · obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image rejected (fun w => ratio n₀ none (countOn w)) h
    have hsub : rejected ⊆ Finset.univ.filter
        (fun v : Labels m => ratio n₀ none (countOn w) ≤ ratio n₀ none (countOn v)) :=
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin v hv⟩
    have hle : (∑ w ∈ rejected, wordWeight (1 / 3) 0 w) ≤
        conditionalTail n₀ m 0 (1 / 3) none (ratio n₀ none (countOn w)) := by
      rw [conditionalTail, ← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun v _ _ => by rw [uniform_word_weight]; positivity)
    have hw₀ : pValue n₀ none (countOn w) ≤ α := (Finset.mem_filter.mp hw).2
    rw [pValue, total_countOn] at hw₀
    exact hle.trans hw₀
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    exact ha

end YangExactTriplesChallenge
