import GreedyAnomaly.Packed

/-! Draft proof terms. Compilation and kernel checking have intentionally not
been run in this contribution. `decide` uses kernel reduction; no native_decide
or project axiom is used. The potentially expensive computation is computed_rows. -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace GreedyAnomaly

theorem universe_counts : treeCodes.length = 105 ∧ splitMasks.length = 25 := by decide +kernel

theorem probability_law :
    (certificateRows.map Prod.snd).sum = 1 ∧
    certificateRows.all (fun row => 0 < row.2) = true := by decide +kernel

theorem table_mode : ∀ i : Fin 105,
    let t := treeCodes[i.val]!
    t ≠ matchingCode → mass certificateRows t + 1 / 250 < mass certificateRows matchingCode := by
  decide +kernel

theorem table_greedy :
    splitMass certificateRows 3 + 1 / 250 < splitMass certificateRows 15 ∧
    splitMass certificateRows 12 + 1 / 250 < splitMass certificateRows 3 ∧
    (∀ i : Fin 25, let s := splitMasks[i.val]!
      s ≠ 15 → s ≠ 3 → s ≠ 12 →
        splitMass certificateRows s + 1 / 250 < splitMass certificateRows 12) := by
  decide +kernel

/-- All leading splits are compatible, but they give a different topology. -/
theorem different_compatible_output :
    compatible 15 3 = true ∧ compatible 15 12 = true ∧ compatible 3 12 = true ∧
    greedyCode ≠ matchingCode ∧ matchingCode ∈ treeCodes ∧ greedyCode ∈ treeCodes := by
  decide +kernel

/-- The exact extremal comparisons printed in the paper, beyond the common
lower bound 1/250. The largest remaining split after the first three is 7. -/
theorem exact_comparison_data :
    mass computedRows matchingCode = 2217360672710225641 / 34332275390625000000 ∧
    mass computedRows greedyCode = 230018965748092281 / 3814697265625000000 ∧
    (∀ i : Fin 105, let t := treeCodes[i.val]!
      t ≠ matchingCode → mass computedRows t ≤ mass computedRows greedyCode) ∧
    mass computedRows matchingCode - mass computedRows greedyCode =
      18398747622174389 / 4291534423828125000 ∧
    splitMass computedRows 12 - splitMass computedRows 7 =
      8824929383439570 / 1907348632812500000 ∧
    (∀ i : Fin 25, let s := splitMasks[i.val]!
      s ≠ 15 → s ≠ 3 → s ≠ 12 →
        splitMass computedRows s ≤ splitMass computedRows 7) := by
  rw [computed_rows]
  decide +kernel

/-- Paper Theorem 1. The unrooted matching tree is uniquely modal, while
strict descending split order starts ef, ab, cd, a different compatible tree. -/
theorem six_taxon_counterexample :
    (∀ i : Fin 105, let t := treeCodes[i.val]!
      t ≠ matchingCode → mass computedRows t + 1 / 250 < mass computedRows matchingCode) ∧
    (splitMass computedRows 3 + 1 / 250 < splitMass computedRows 15 ∧
      splitMass computedRows 12 + 1 / 250 < splitMass computedRows 3 ∧
      (∀ i : Fin 25, let s := splitMasks[i.val]!
        s ≠ 15 → s ≠ 3 → s ≠ 12 →
          splitMass computedRows s + 1 / 250 < splitMass computedRows 12)) ∧
    compatible 15 3 = true ∧ compatible 15 12 = true ∧ compatible 3 12 = true ∧
    greedyCode ≠ matchingCode := by
  rw [computed_rows]
  exact ⟨table_mode, table_greedy, different_compatible_output.1,
    different_compatible_output.2.1, different_compatible_output.2.2.1,
    different_compatible_output.2.2.2.1⟩

/-- The formal finite-history law is normalized and strictly positive. -/
theorem msc_probability_law :
    (computedRows.map Prod.snd).sum = 1 ∧
    computedRows.all (fun row => 0 < row.2) = true := by
  rw [computed_rows]
  exact probability_law

/-- Paper Theorem 2, scalar form; apply to each topology or split comparison. -/
theorem margin_survives {a b a' b' ε δ : ℝ}
    (gap : b + δ < a) (lower : a - ε ≤ a') (upper : b' ≤ b + ε)
    (radius : 2 * ε ≤ δ) : b' < a' := by
  linarith

/-- The modal conclusion survives coordinatewise errors at most 1/1000. -/
theorem robust_mode (p : Nat → ℝ)
    (error : ∀ t, (mass computedRows t : ℝ) - 1 / 1000 ≤ p t ∧
      p t ≤ (mass computedRows t : ℝ) + 1 / 1000) :
    ∀ i : Fin 105, let t := treeCodes[i.val]!
      t ≠ matchingCode → p t < p matchingCode := by
  rw [computed_rows] at error
  intro i
  dsimp only
  intro ht
  have gapQ := table_mode i ht
  have gap : (mass certificateRows (treeCodes[i.val]!) : ℝ) + 1 / 250 <
      (mass certificateRows matchingCode : ℝ) := by
    have castGap := (Rat.cast_lt (K := ℝ)).mpr gapQ
    push_cast at castGap
    exact castGap
  exact margin_survives (ε := (1 / 1000 : ℝ)) (δ := (1 / 250 : ℝ))
    gap (error matchingCode).1 (error _).2 (by norm_num)

/-- The first three split choices survive the same perturbation radius. -/
theorem robust_split_order (q : Nat → ℝ)
    (error : ∀ s, (splitMass computedRows s : ℝ) - 1 / 1000 ≤ q s ∧
      q s ≤ (splitMass computedRows s : ℝ) + 1 / 1000) :
    q 3 < q 15 ∧ q 12 < q 3 ∧
    (∀ i : Fin 25, let s := splitMasks[i.val]!
      s ≠ 15 → s ≠ 3 → s ≠ 12 → q s < q 12) := by
  rw [computed_rows] at error
  have transfer (a b : Nat)
      (h : splitMass certificateRows b + 1 / 250 < splitMass certificateRows a) :
      q b < q a := by
    have gap : (splitMass certificateRows b : ℝ) + 1 / 250 <
        (splitMass certificateRows a : ℝ) := by
      have castGap := (Rat.cast_lt (K := ℝ)).mpr h
      push_cast at castGap
      exact castGap
    exact margin_survives (ε := (1 / 1000 : ℝ)) (δ := (1 / 250 : ℝ))
      gap (error a).1 (error b).2 (by norm_num)
  refine ⟨transfer 15 3 table_greedy.1, transfer 3 12 table_greedy.2.1, ?_⟩
  intro i
  dsimp only
  intro h15 h3 h12
  exact transfer 12 _ (table_greedy.2.2 i h15 h3 h12)

/-- A mixture with contamination ε changes each event by at most ε. -/
theorem contamination_bound {p r ε : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hε : 0 ≤ ε) :
    p - ε ≤ (1 - ε) * p + ε * r ∧
    (1 - ε) * p + ε * r ≤ p + ε := by
  constructor
  · nlinarith [mul_nonneg hε hr, mul_nonneg hε (sub_nonneg.mpr hp1)]
  · nlinarith [mul_nonneg hε hp, mul_nonneg hε (sub_nonneg.mpr hr1)]

end GreedyAnomaly
