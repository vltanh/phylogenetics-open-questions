import PAMTraps.Metric

namespace PAMTraps

open scoped BigOperators

private theorem sum_unselected_const {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (c : ℝ) :
    (∑ i : α, if i ∈ s then 0 else c) = ((Fintype.card α - s.card : ℕ) : ℝ) * c := by
  have hf : Finset.univ.filter (fun i : α => i ∉ s) = Finset.univ \ s := by
    ext i; simp
  calc
    (∑ i : α, if i ∈ s then 0 else c) =
        ∑ i ∈ Finset.univ.filter (fun i : α => i ∉ s), c := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i ∈ s <;> simp [h]
    _ = ((Fintype.card α - s.card : ℕ) : ℝ) * c := by
      rw [hf]
      simp [Finset.card_sdiff, Finset.subset_univ, nsmul_eq_mul]

theorem cost_expanded {k : ℕ} (s : Selection k) :
    cost s =
      (if s.anchor then 0 else 5 * k * (2 * k + 1) * (1 + minRadius s)) +
      (((k - 1) - s.longs.card : ℕ) : ℝ) *
        ((6 * k + 1) * (6 * k + 1 + minRadius s)) +
      ((k - s.mediums.card : ℕ) : ℝ) *
        (6 * k * (2 * k + 1) * (2 + minRadius s)) := by
  let longValue : ℝ := (6 * k + 1) * (6 * k + 1 + minRadius s)
  let mediumValue : ℝ := 6 * k * (2 * k + 1) * (2 + minRadius s)
  have longSum : (∑ i : Fin (k - 1),
      mass k (.inr (.inl i)) * nearest s (.inr (.inl i))) =
      (((k - 1) - s.longs.card : ℕ) : ℝ) * longValue := by
    calc
      _ = ∑ i : Fin (k - 1), if i ∈ s.longs then 0 else longValue := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ s.longs <;> simp [nearest, Selected, mass, radius, longValue, h]
      _ = _ := by simpa only [Fintype.card_fin] using sum_unselected_const s.longs longValue
  have mediumSum : (∑ i : Fin k,
      mass k (.inr (.inr i)) * nearest s (.inr (.inr i))) =
      ((k - s.mediums.card : ℕ) : ℝ) * mediumValue := by
    calc
      _ = ∑ i : Fin k, if i ∈ s.mediums then 0 else mediumValue := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ s.mediums <;> simp [nearest, Selected, mass, radius, mediumValue, h]
      _ = _ := by simpa only [Fintype.card_fin] using sum_unselected_const s.mediums mediumValue
  simp only [cost, Fintype.sum_sum_type]
  rw [longSum, mediumSum]
  cases h : s.anchor <;>
    simp [nearest, Selected, mass, radius, longValue, mediumValue, h, add_assoc]

/-- The two exact cost formulas cover every labelled feasible selection. -/
theorem cost_profile {k : ℕ} (s : Selection k) (hk : 1 ≤ k) (hf : Feasible s) :
    cost s = if s.anchor then baseline k + 2 * s.mediums.card
      else baseline k + ((k : ℝ) - s.mediums.card) * slope k - gap k := by
  have hl : s.longs.card ≤ k - 1 := by simpa using Finset.card_le_univ s.longs
  have hm : s.mediums.card ≤ k := by simpa using Finset.card_le_univ s.mediums
  rw [cost_expanded, Nat.cast_sub hl, Nat.cast_sub hm, Nat.cast_sub hk]
  cases ha : s.anchor with
  | true =>
    have hc : 1 + s.longs.card + s.mediums.card = k := by
      simpa [Feasible, size, ha] using hf
    have hcr : (1 : ℝ) + s.longs.card + s.mediums.card = k := by exact_mod_cast hc
    have hlr : (s.longs.card : ℝ) = (k : ℝ) - 1 - s.mediums.card := by linarith
    simp only [minRadius, ha, if_true]
    rw [hlr]
    simp only [baseline, slope, gap]
    ring
  | false =>
    have hc : s.longs.card + s.mediums.card = k := by
      simpa [Feasible, size, ha] using hf
    have hcr : (s.longs.card : ℝ) + s.mediums.card = k := by exact_mod_cast hc
    have hlr : (s.longs.card : ℝ) = (k : ℝ) - s.mediums.card := by linarith
    simp only [minRadius, ha, Bool.false_eq_true, if_false]
    rw [hlr]
    simp only [baseline, slope, gap]
    ring

theorem bad_feasible (k : ℕ) (hk : 1 ≤ k) : Feasible (bad k) := by
  simp [Feasible, size, bad]
  omega

theorem good_feasible (k : ℕ) : Feasible (good k) := by simp [Feasible, size, good]

theorem bad_cost (k : ℕ) (hk : 1 ≤ k) : cost (bad k) = baseline k := by
  simpa [bad] using cost_profile (bad k) hk (bad_feasible k hk)

theorem good_cost (k : ℕ) (hk : 1 ≤ k) : cost (good k) = baseline k - gap k := by
  simpa [good] using cost_profile (good k) hk (good_feasible k)

theorem no_medium_iff_bad {k : ℕ} (s : Selection k) (hk : 1 ≤ k)
    (hf : Feasible s) : s.mediums.card = 0 ↔ s = bad k := by
  constructor
  · intro hm
    have hme : s.mediums = ∅ := Finset.card_eq_zero.mp hm
    have ha : s.anchor = true := by
      cases h : s.anchor
      · have hp := (mediums_nonempty_of_no_anchor s hk hf h).card_pos
        omega
      · rfl
    have hl : s.longs.card = k - 1 := by
      have hc : 1 + s.longs.card = k := by simpa [Feasible, size, ha, hm] using hf
      omega
    have hlu : s.longs = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [hl])
    cases s
    simp_all [bad]
  · rintro rfl; simp [bad]

theorem all_medium_iff_good {k : ℕ} (s : Selection k) (hf : Feasible s) :
    s.mediums.card = k ↔ s = good k := by
  constructor
  · intro hm
    have hlu : s.longs = ∅ := by
      apply Finset.card_eq_zero.mp
      have hc := hf
      unfold Feasible size at hc
      omega
    have ha : s.anchor = false := by
      cases h : s.anchor
      · rfl
      · have hc := hf
        simp [Feasible, size, h, hm] at hc
    have hmu : s.mediums = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [hm])
    cases s
    simp_all [good]
  · rintro rfl; simp [good]

theorem slope_pos (k : ℕ) (hk : 1 ≤ k) : 0 < slope k := by
  have hr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  dsimp [slope]
  nlinarith [sq_nonneg ((k : ℝ) - 1)]

theorem slope_sub_gap_ge_two (k : ℕ) (hk : 2 ≤ k) : 2 ≤ slope k - gap k := by
  have hr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  dsimp [slope, gap]
  nlinarith [sq_nonneg ((k : ℝ) - 2)]

/-- Every intermediate selection is at least two units worse than the bad selection. -/
theorem intermediate_gap {k : ℕ} (s : Selection k) (hk : 2 ≤ k) (hf : Feasible s)
    (hpos : 0 < s.mediums.card) (hlt : s.mediums.card < k) :
    cost (bad k) + 2 ≤ cost s := by
  have hk1 : 1 ≤ k := by omega
  rw [bad_cost k hk1, cost_profile s hk1 hf]
  cases ha : s.anchor with
  | true =>
    simp only [ha, if_true]
    have hjn : 1 ≤ s.mediums.card := by omega
    have hj : (1 : ℝ) ≤ s.mediums.card := by exact_mod_cast hjn
    linarith
  | false =>
    simp only [ha, Bool.false_eq_true, if_false]
    have hjn : s.mediums.card + 1 ≤ k := by omega
    have hj : (s.mediums.card : ℝ) + 1 ≤ k := by exact_mod_cast hjn
    have hs := le_of_lt (slope_pos k hk1)
    have hp : 0 ≤ (((k : ℝ) - s.mediums.card) - 1) * slope k :=
      mul_nonneg (by linarith) hs
    have hg := slope_sub_gap_ge_two k hk
    nlinarith

/-- A bad strict local optimum for every exchange radius smaller than k. -/
theorem all_proper_exchanges_worse {k : ℕ} (s : Selection k) (hk : 2 ≤ k)
    (hf : Feasible s) (hpos : 0 < exchanges (bad k) s)
    (hlt : exchanges (bad k) s < k) : cost (bad k) + 2 ≤ cost s := by
  rw [exchanges_bad] at hpos hlt
  exact intermediate_gap s hk hf hpos hlt

theorem good_improves_bad (k : ℕ) (hk : 1 ≤ k) : cost (good k) < cost (bad k) := by
  rw [good_cost k hk, bad_cost k hk]
  have hg : 0 < gap k := by dsimp [gap]; positivity
  linarith

/-- The all-medium selection is the unique global optimum. -/
theorem good_unique {k : ℕ} (s : Selection k) (hk : 2 ≤ k) (hf : Feasible s)
    (hne : s ≠ good k) : cost (good k) < cost s := by
  have hk1 : 1 ≤ k := by omega
  by_cases hz : s.mediums.card = 0
  · have he := (no_medium_iff_bad s hk1 hf).mp hz
    rw [he]
    exact good_improves_bad k hk1
  · have hpos : 0 < s.mediums.card := Nat.pos_of_ne_zero hz
    have hm : s.mediums.card ≤ k := by simpa using Finset.card_le_univ s.mediums
    have hlt : s.mediums.card < k := by
      have hneq : s.mediums.card ≠ k := by
        intro he; exact hne ((all_medium_iff_good s hf).mp he)
      omega
    have hgap := intermediate_gap s hk hf hpos hlt
    have hbetter := good_improves_bad k hk1
    linarith

/-- The only improving k-set is disjoint from the bad k-set, and has swap radius k. -/
theorem escape_iff_good {k : ℕ} (s : Selection k) (hk : 2 ≤ k) (hf : Feasible s) :
    cost s < cost (bad k) ↔ s = good k := by
  constructor
  · intro h
    by_contra hne
    have hk1 : 1 ≤ k := by omega
    by_cases hz : s.mediums.card = 0
    · have he := (no_medium_iff_bad s hk1 hf).mp hz
      subst s; exact (lt_irrefl _ h)
    · have hm : s.mediums.card ≤ k := by simpa using Finset.card_le_univ s.mediums
      have hlt : s.mediums.card < k := by
        have hneq : s.mediums.card ≠ k := by
          intro he; exact hne ((all_medium_iff_good s hf).mp he)
        omega
      have hg := intermediate_gap s hk hf (Nat.pos_of_ne_zero hz) hlt
      linarith
  · rintro rfl
    exact good_improves_bad k (by omega)

theorem improving_exchange_radius {k : ℕ} (s : Selection k) (hk : 2 ≤ k)
    (hf : Feasible s) (hi : cost s < cost (bad k)) : exchanges (bad k) s = k := by
  have he := (escape_iff_good s hk hf).mp hi
  rw [he, exchanges_bad]
  simp [good]

/-- General cost perturbations below one unit preserve each certified two-unit comparison. -/
theorem perturbed_gap {α : Type*} (f g : α → ℝ) (x y : α) (δ : ℝ)
    (hxy : f x + 2 ≤ f y) (hδ : δ < 1)
    (hx : |g x - f x| ≤ δ) (hy : |g y - f y| ≤ δ) : g x < g y := by
  have hx' := (abs_le.mp hx).2
  have hy' := (abs_le.mp hy).1
  linarith

end PAMTraps
