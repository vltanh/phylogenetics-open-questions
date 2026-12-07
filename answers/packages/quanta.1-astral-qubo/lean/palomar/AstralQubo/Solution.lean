import AstralQubo.Model

open scoped BigOperators

namespace AstralQuboDraft

theorem quartet_cardinality_slack (a b s : ℕ) (hTotal : a + b ≤ 4)
    (hScore : s ≤ if 0 < a ∧ 0 < b ∧ a + b < 4 then 1 else 0) :
    (s : ℚ) + quartetCap a + quartetCap b ≤ quartetCap (a + b) := by
  have aBound : a < 5 := by omega
  have bBound : b < 5 := by omega
  have sBound : s < 2 := by split at hScore <;> omega
  interval_cases a <;> interval_cases b <;> interval_cases s <;>
    norm_num [quartetCap] at *

private theorem potential_row_sum {A : Type*} [DecidableEq A]
    (root block : Finset A) (potential : Finset A → ℚ) (v : ℚ)
    (hsub : block ⊆ root) (hne : block.Nonempty)
    (hLeaf : ∀ a, potential {a} = 0) :
    (∑ c ∈ root.powerset.filter (fun c => 2 ≤ c.card),
      potential c * (if block = c then v else 0)) = potential block * v := by
  classical
  by_cases hbig : 2 ≤ block.card
  · rw [Finset.sum_eq_single block]
    · simp
    · intro c _ h
      simp [Ne.symm h]
    · simp [hsub, hbig]
  · have hCard : block.card = 1 := by
      have := Finset.card_pos.mpr hne
      omega
    rcases Finset.card_eq_one.mp hCard with ⟨a, rfl⟩
    rw [hLeaf, zero_mul, Finset.sum_eq_zero]
    intro c hc
    have h : {a} ≠ c := by
      intro he
      subst c
      simpa using (Finset.mem_filter.mp hc).2
    simp [h]

theorem feasible_qubo_value {A P : Type*} [DecidableEq A] [Fintype P]
    (rule : P → SplitRule A) (root : Finset A) (hRoot : 2 ≤ root.card)
    (hRules : ∀ p, (rule p).admissible root)
    (potential : Finset A → ℚ) (hLeaf : ∀ a, potential {a} = 0)
    (weight : P → ℚ) (penalty : ℚ) (bits : P → Bool)
    (valid : balanced rule root (fun p => bitValue (bits p))) :
    quboEnergy rule root potential weight penalty bits = potential root - score weight bits := by
  classical
  let rows := root.powerset.filter (fun c => 2 ≤ c.card)
  let v : P → ℚ := fun p => bitValue (bits p)
  have hzero : ∀ c ∈ rows, residual rule root c v = 0 := by
    intro c hc
    exact valid c (Finset.mem_powerset.mp (Finset.mem_filter.mp hc).1)
      (Finset.mem_filter.mp hc).2
  have hEnergy : (∑ c ∈ rows, (residual rule root c v) ^ 2) = 0 := by
    exact Finset.sum_eq_zero (by intro c hc; simp [hzero c hc])
  have hTel : (∑ c ∈ rows, potential c * residual rule root c v) =
      (∑ p, (potential (rule p).parent - potential (rule p).left -
        potential (rule p).right) * v p) - potential root := by
    simp only [residual, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := rows), Finset.sum_comm (s := rows)]
    have leftRight (p : P) (c : Finset A) :
        (if (rule p).left = c ∨ (rule p).right = c then v p else 0) =
          (if (rule p).left = c then v p else 0) +
          (if (rule p).right = c then v p else 0) := by
      have hne : (rule p).left ≠ (rule p).right := by
        intro eq
        have h := (hRules p).2.2.1
        rw [← eq, disjoint_self] at h
        exact (hRules p).1.ne_empty h
      by_cases hl : (rule p).left = c <;> by_cases hr : (rule p).right = c
      · exact False.elim (hne (hl.trans hr.symm))
      · simp [hl, hr]
      · simp [hl, hr]
      · simp [hl, hr]
    have subsets (p : P) : (rule p).left ⊆ root ∧ (rule p).right ⊆ root := by
      rcases hRules p with ⟨_, _, _, union, hp⟩
      exact ⟨(show (rule p).left ⊆ (rule p).parent from union ▸ Finset.subset_union_left).trans hp,
        (show (rule p).right ⊆ (rule p).parent from union ▸ Finset.subset_union_right).trans hp⟩
    have hparents : (∑ p, ∑ c ∈ rows, potential c *
        (if (rule p).parent = c then v p else 0)) =
        ∑ p, potential (rule p).parent * v p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp : (rule p).parent.Nonempty := by
        rw [← (hRules p).2.2.2.1]
        exact (hRules p).1.mono Finset.subset_union_left
      exact potential_row_sum root _ potential _ (hRules p).2.2.2.2 hp hLeaf
    have hchildren : (∑ p, ∑ c ∈ rows, potential c *
        (if (rule p).left = c ∨ (rule p).right = c then v p else 0)) =
        ∑ p, (potential (rule p).left + potential (rule p).right) * v p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [leftRight, mul_add, Finset.sum_add_distrib, add_mul]
      rw [potential_row_sum root _ potential _ (subsets p).1 (hRules p).1 hLeaf,
        potential_row_sum root _ potential _ (subsets p).2 (hRules p).2.1 hLeaf]
    have hconst : (∑ c ∈ rows, potential c * (if c = root then (1 : ℚ) else 0)) =
        potential root := by
      simpa only [eq_comm, mul_one] using
        potential_row_sum root root potential 1 (fun _ h => h)
          (Finset.card_pos.mp (by omega)) hLeaf
    rw [hparents, hchildren, hconst]
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hlinear : (∑ c ∈ rows, potential c * residual rule root c v) = 0 :=
    Finset.sum_eq_zero (by intro c hc; simp [hzero c hc])
  rw [hlinear] at hTel
  unfold quboEnergy
  change score (slack rule potential weight) bits + penalty *
    (∑ c ∈ rows, (residual rule root c v) ^ 2) = _
  rw [hEnergy, mul_zero, add_zero]
  simp only [score, slack, sub_mul, Finset.sum_sub_distrib] at *
  dsimp only [v] at hTel
  linarith

theorem gap_penalty_exact {A P : Type*} [DecidableEq A] [Fintype P]
    (rule : P → SplitRule A) (root : Finset A) (hRoot : 2 ≤ root.card)
    (hRules : ∀ p, (rule p).admissible root)
    (potential : Finset A → ℚ) (hLeaf : ∀ a, potential {a} = 0)
    (weight : P → ℚ) (hSlack : ∀ p, 0 ≤ slack rule potential weight p)
    (penalty : ℚ) (incumbent minimizing : P → Bool)
    (hIncumbent : balanced rule root (fun p => bitValue (incumbent p)))
    (hPenalty : potential root - score weight incumbent < penalty)
    (hMin : ∀ bits, quboEnergy rule root potential weight penalty minimizing ≤
      quboEnergy rule root potential weight penalty bits) :
    balanced rule root (fun p => bitValue (minimizing p)) ∧
      ∀ bits, balanced rule root (fun p => bitValue (bits p)) →
        score weight bits ≤ score weight minimizing := by
  classical
  have hIncValue := feasible_qubo_value rule root hRoot hRules potential hLeaf
    weight penalty incumbent hIncumbent
  have hSlackSum (v : P → Bool) : 0 ≤ score (slack rule potential weight) v := by
    exact Finset.sum_nonneg (by
      intro p _
      exact mul_nonneg (hSlack p) (by cases v p <;> norm_num [bitValue]))
  have hPos : 0 < penalty := by
    have hv := hSlackSum incumbent
    have hEq : quboEnergy rule root potential weight penalty incumbent =
        score (slack rule potential weight) incumbent := by
      unfold quboEnergy
      rw [Finset.sum_eq_zero, mul_zero, add_zero]
      intro c hc
      rw [hIncumbent c (Finset.mem_powerset.mp (Finset.mem_filter.mp hc).1)
        (Finset.mem_filter.mp hc).2]
      norm_num
    linarith
  have hValid : balanced rule root (fun p => bitValue (minimizing p)) := by
    by_contra hn
    simp only [balanced, not_forall] at hn
    obtain ⟨c, hc, hcard, hbad⟩ := hn
    have hmem : c ∈ root.powerset.filter (fun d => 2 ≤ d.card) := by simp [hc, hcard]
    let z : ℤ := (∑ p, if (rule p).parent = c then (if minimizing p then 1 else 0) else 0) -
      (∑ p, if (rule p).left = c ∨ (rule p).right = c then (if minimizing p then 1 else 0) else 0) -
      (if c = root then 1 else 0)
    have hz : (z : ℚ) = residual rule root c (fun p => bitValue (minimizing p)) := by
      unfold z residual bitValue
      push_cast
      congr 1
    have hz0 : z ≠ 0 := by intro h; apply hbad; rw [← hz, h]; norm_num
    have hzsq : (1 : ℤ) ≤ z ^ 2 := by
      rcases lt_or_gt_of_ne hz0 with h | h <;> nlinarith [show z ≤ -1 ∨ 1 ≤ z by omega]
    have hcSq : (1 : ℚ) ≤ (residual rule root c (fun p => bitValue (minimizing p))) ^ 2 := by
      rw [← hz]
      exact_mod_cast hzsq
    have hs := Finset.single_le_sum
      (f := fun d => (residual rule root d (fun p => bitValue (minimizing p))) ^ 2)
      (fun d _ => sq_nonneg _) hmem
    have hLower : penalty ≤ quboEnergy rule root potential weight penalty minimizing := by
      unfold quboEnergy
      have hm := mul_le_mul_of_nonneg_left (hcSq.trans hs) hPos.le
      linarith [hSlackSum minimizing]
    linarith [hMin incumbent]
  refine ⟨hValid, fun bits hv => ?_⟩
  have hm := hMin bits
  rw [feasible_qubo_value rule root hRoot hRules potential hLeaf weight penalty minimizing hValid,
    feasible_qubo_value rule root hRoot hRules potential hLeaf weight penalty bits hv] at hm
  linarith

theorem hamming_linearization {P : Type*} [Fintype P] (sample bits : P → Bool) :
    hamming sample bits =
      (∑ p, bitValue (sample p)) -
      (∑ p, (2 * bitValue (sample p) - 1) * bitValue (bits p)) := by
  unfold hamming
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases sample p <;> cases bits p <;> norm_num [bitValue]

end AstralQuboDraft
